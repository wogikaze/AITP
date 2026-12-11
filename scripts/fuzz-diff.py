#!/usr/bin/env python3
"""Boundary test suite + 10,000-case property-based & mutation differential fuzzer for AITP.

Compares AITP against an external reference checker (e.g. official Lean 4
`leanchecker --from-export`) across:
  1. Hand-crafted soundness & completeness boundary cases:
     - proof irrelevance (PProd, universe-polymorphic Box, PSigma, Or)
     - function eta & structure eta (and non-eta on indexed/multi-ctor types)
     - universe level algebra (max, imax, succ, param mismatch on compare_heads)
     - quotient types (Quot.lift, Quot.mk inside constructors)
     - dependent types, constructor parameter/field comparison, Nat/BigUint
  2. Property-based well-typed / adversarial Lean 4 NDJSON generator
  3. Rich NDJSON mutator seeded from real Arena cases
  4. Randomized AITP runtime knobs (GC limit, worker count, chunk size,
     NbE/fast_eval/scanner/session cache toggles)
  5. Automatic delta-shrinker + reproduction case saving on any disagreement.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import random
import shlex
import subprocess
import sys
import tempfile
import time


# ---------------------------------------------------------------------------
# Minimal Lean 4 NDJSON export builder (format 3.1.0)
# ---------------------------------------------------------------------------

class NdjsonBuilder:
    def __init__(self):
        self.lines = [
            json.dumps(
                {
                    "meta": {
                        "exporter": {"name": "aitp-fuzz", "version": "1.0.0"},
                        "format": {"version": "3.1.0"},
                        "lean": {"githash": "0", "version": "4.35.0"},
                    }
                },
                separators=(",", ":"),
            )
        ]
        self._names = {(): 0}
        self._next_name = 1
        self._levels = {("zero",): 0}
        self._next_level = 1
        self._exprs = {}
        self._next_expr = 0
        self._declared = set()

    def name(self, dotted: str) -> int:
        if not dotted:
            return 0
        parts = tuple(dotted.split("."))
        if parts in self._names:
            return self._names[parts]
        cur = ()
        cur_id = 0
        for p in parts:
            nxt = cur + (p,)
            if nxt in self._names:
                cur_id = self._names[nxt]
            else:
                nid = self._next_name
                self._next_name += 1
                self._names[nxt] = nid
                self.lines.append(
                    json.dumps({"in": nid, "str": {"pre": cur_id, "str": p}}, separators=(",", ":"))
                )
                cur_id = nid
            cur = nxt
        return cur_id

    def lzero(self) -> int:
        return 0

    def lsucc(self, u: int) -> int:
        key = ("succ", u)
        if key in self._levels:
            return self._levels[key]
        lid = self._next_level
        self._next_level += 1
        self._levels[key] = lid
        self.lines.append(json.dumps({"il": lid, "succ": u}, separators=(",", ":")))
        return lid

    def lmax(self, a: int, b: int) -> int:
        key = ("max", a, b)
        if key in self._levels:
            return self._levels[key]
        lid = self._next_level
        self._next_level += 1
        self._levels[key] = lid
        self.lines.append(json.dumps({"il": lid, "max": [a, b]}, separators=(",", ":")))
        return lid

    def limax(self, a: int, b: int) -> int:
        key = ("imax", a, b)
        if key in self._levels:
            return self._levels[key]
        lid = self._next_level
        self._next_level += 1
        self._levels[key] = lid
        self.lines.append(json.dumps({"il": lid, "imax": [a, b]}, separators=(",", ":")))
        return lid

    def lparam(self, pname: str) -> int:
        nid = self.name(pname)
        key = ("param", nid)
        if key in self._levels:
            return self._levels[key]
        lid = self._next_level
        self._next_level += 1
        self._levels[key] = lid
        self.lines.append(json.dumps({"il": lid, "param": nid}, separators=(",", ":")))
        return lid

    def _emit_expr(self, key, obj: dict) -> int:
        if key in self._exprs:
            return self._exprs[key]
        eid = self._next_expr
        self._next_expr += 1
        self._exprs[key] = eid
        obj["ie"] = eid
        self.lines.append(json.dumps(obj, separators=(",", ":")))
        return eid

    def bvar(self, idx: int) -> int:
        return self._emit_expr(("bvar", idx), {"bvar": idx})

    def sort(self, lvl: int) -> int:
        return self._emit_expr(("sort", lvl), {"sort": lvl})

    def prop(self) -> int:
        return self.sort(self.lzero())

    def type0(self) -> int:
        return self.sort(self.lsucc(self.lzero()))

    def const(self, cname: str, us=()) -> int:
        nid = self.name(cname)
        us_t = tuple(us)
        return self._emit_expr(("const", nid, us_t), {"const": {"name": nid, "us": list(us_t)}})

    def app(self, fn: int, arg: int) -> int:
        return self._emit_expr(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

    def apps(self, fn: int, *args: int) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._emit_expr(
            ("lam", nid, ty, body, bi),
            {"lam": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
        )

    def forall(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._emit_expr(
            ("forallE", nid, ty, body, bi),
            {"forallE": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
        )

    def let(self, bname: str, ty: int, val: int, body: int) -> int:
        nid = self.name(bname)
        return self._emit_expr(
            ("letE", nid, ty, val, body),
            {"letE": {"name": nid, "type": ty, "value": val, "body": body, "nondep": False}},
        )

    def nat_lit(self, n: int) -> int:
        s = str(n)
        return self._emit_expr(("natVal", s), {"natVal": s})

    def str_lit(self, s: str) -> int:
        return self._emit_expr(("strVal", s), {"strVal": s})

    def proj(self, type_name: str, idx: int, struct_e: int) -> int:
        nid = self.name(type_name)
        return self._emit_expr(
            ("proj", nid, idx, struct_e),
            {"proj": {"typeName": nid, "idx": idx, "struct": struct_e}},
        )

    def add_axiom(self, cname: str, ty: int, lparams=()):
        if cname in self._declared:
            return
        self._declared.add(cname)
        self.lines.append(
            json.dumps(
                {
                    "axiom": {
                        "name": self.name(cname),
                        "levelParams": [self.name(p) for p in lparams],
                        "type": ty,
                        "isUnsafe": False,
                    }
                },
                separators=(",", ":"),
            )
        )

    def add_def(self, cname: str, ty: int, val: int, lparams=(), height: int = 1):
        if cname in self._declared:
            return
        self._declared.add(cname)
        nid = self.name(cname)
        self.lines.append(
            json.dumps(
                {
                    "def": {
                        "all": [nid],
                        "name": nid,
                        "levelParams": [self.name(p) for p in lparams],
                        "type": ty,
                        "value": val,
                        "hints": {"regular": height},
                        "safety": "safe",
                    }
                },
                separators=(",", ":"),
            )
        )

    def add_thm(self, cname: str, ty: int, val: int, lparams=()):
        if cname in self._declared:
            return
        self._declared.add(cname)
        nid = self.name(cname)
        self.lines.append(
            json.dumps(
                {
                    "thm": {
                        "all": [nid],
                        "name": nid,
                        "levelParams": [self.name(p) for p in lparams],
                        "type": ty,
                        "value": val,
                    }
                },
                separators=(",", ":"),
            )
        )

    # ---- Standard Lean 4 prelude declarations ----

    def ensure_eq(self):
        if "Eq" in self._declared:
            return
        self._declared.add("Eq")
        u1 = self.lparam("u_1")
        u = self.lparam("u")
        eq_ty = self.forall(
            "α",
            self.sort(u1),
            self.forall("a", self.bvar(0), self.forall("b", self.bvar(1), self.prop())),
            "implicit",
        )
        refl_ty = self.forall(
            "α",
            self.sort(u1),
            self.forall(
                "a",
                self.bvar(0),
                self.apps(self.const("Eq", [u1]), self.bvar(1), self.bvar(0), self.bvar(0)),
            ),
            "implicit",
        )
        motive_ty = self.forall(
            "b",
            self.bvar(1),
            self.forall(
                "h",
                self.apps(self.const("Eq", [u1]), self.bvar(2), self.bvar(1), self.bvar(0)),
                self.sort(u),
            ),
        )
        # under α(#2), a(#1), motive(#0): motive a (Eq.refl α a)
        minor_ty = self.apps(
            self.bvar(0),
            self.bvar(1),
            self.apps(self.const("Eq.refl", [u1]), self.bvar(2), self.bvar(1)),
        )
        rec_ty = self.forall(
            "α",
            self.sort(u1),
            self.forall(
                "a",
                self.bvar(0),
                self.forall(
                    "motive",
                    motive_ty,
                    self.forall(
                        "refl",
                        minor_ty,
                        self.forall(
                            "b",
                            self.bvar(3),
                            self.forall(
                                "t",
                                self.apps(
                                    self.const("Eq", [u1]), self.bvar(4), self.bvar(3), self.bvar(0)
                                ),
                                self.apps(self.bvar(3), self.bvar(1), self.bvar(0)),
                            ),
                            "implicit",
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs = self.lam(
            "α",
            self.sort(u1),
            self.lam(
                "a",
                self.bvar(0),
                self.lam("motive", motive_ty, self.lam("refl", minor_ty, self.bvar(0))),
            ),
            "implicit",
        )
        eq_n = self.name("Eq")
        refl_n = self.name("Eq.refl")
        rec_n = self.name("Eq.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [eq_n],
                                "ctors": [refl_n],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u_1")],
                                "name": eq_n,
                                "numIndices": 1,
                                "numNested": 0,
                                "numParams": 2,
                                "type": eq_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": eq_n,
                                "isUnsafe": False,
                                "levelParams": [self.name("u_1")],
                                "name": refl_n,
                                "numFields": 0,
                                "numParams": 2,
                                "type": refl_ty,
                            }
                        ],
                        "recs": [
                            {
                                "all": [eq_n],
                                "isUnsafe": False,
                                "k": True,
                                "levelParams": [self.name("u"), self.name("u_1")],
                                "name": rec_n,
                                "numIndices": 1,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 2,
                                "rules": [{"ctor": refl_n, "nfields": 0, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_true(self):
        if "True" in self._declared:
            return
        self._declared.add("True")
        u = self.lparam("u")
        true_c = self.const("True")
        intro_c = self.const("True.intro")
        motive_ty = self.forall("t", true_c, self.sort(u))
        minor_ty = self.app(self.bvar(0), intro_c)
        rec_ty = self.forall(
            "motive",
            motive_ty,
            self.forall(
                "intro",
                minor_ty,
                self.forall("t", true_c, self.app(self.bvar(2), self.bvar(0))),
            ),
            "implicit",
        )
        rhs = self.lam("motive", motive_ty, self.lam("intro", minor_ty, self.bvar(0)))
        tn, in_, rn = self.name("True"), self.name("True.intro"), self.name("True.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [tn],
                                "ctors": [in_],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": tn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 0,
                                "type": self.prop(),
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": tn,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": in_,
                                "numFields": 0,
                                "numParams": 0,
                                "type": true_c,
                            }
                        ],
                        "recs": [
                            {
                                "all": [tn],
                                "isUnsafe": False,
                                "k": True,
                                "levelParams": [self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 0,
                                "rules": [{"ctor": in_, "nfields": 0, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_or(self):
        if "Or" in self._declared:
            return
        self._declared.add("Or")
        or_ty = self.forall("a", self.prop(), self.forall("b", self.prop(), self.prop()))
        inl_ty = self.forall(
            "a",
            self.prop(),
            self.forall(
                "b",
                self.prop(),
                self.forall("h", self.bvar(1), self.apps(self.const("Or"), self.bvar(2), self.bvar(1))),
            ),
            "implicit",
        )
        inr_ty = self.forall(
            "a",
            self.prop(),
            self.forall(
                "b",
                self.prop(),
                self.forall("h", self.bvar(0), self.apps(self.const("Or"), self.bvar(2), self.bvar(1))),
            ),
            "implicit",
        )
        motive_ty = self.forall("t", self.apps(self.const("Or"), self.bvar(1), self.bvar(0)), self.prop())
        m_inl = self.forall(
            "h",
            self.bvar(2),
            self.app(self.bvar(1), self.apps(self.const("Or.inl"), self.bvar(3), self.bvar(2), self.bvar(0))),
        )
        m_inr = self.forall(
            "h",
            self.bvar(2),
            self.app(self.bvar(2), self.apps(self.const("Or.inr"), self.bvar(4), self.bvar(3), self.bvar(0))),
        )
        rec_ty = self.forall(
            "a",
            self.prop(),
            self.forall(
                "b",
                self.prop(),
                self.forall(
                    "motive",
                    motive_ty,
                    self.forall(
                        "inl",
                        m_inl,
                        self.forall(
                            "inr",
                            m_inr,
                            self.forall(
                                "t",
                                self.apps(self.const("Or"), self.bvar(4), self.bvar(3)),
                                self.app(self.bvar(3), self.bvar(0)),
                            ),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs_inl = self.lam(
            "a",
            self.prop(),
            self.lam(
                "b",
                self.prop(),
                self.lam(
                    "motive",
                    motive_ty,
                    self.lam(
                        "inl",
                        m_inl,
                        self.lam("inr", m_inr, self.lam("h", self.bvar(4), self.app(self.bvar(2), self.bvar(0)))),
                    ),
                ),
            ),
        )
        rhs_inr = self.lam(
            "a",
            self.prop(),
            self.lam(
                "b",
                self.prop(),
                self.lam(
                    "motive",
                    motive_ty,
                    self.lam(
                        "inl",
                        m_inl,
                        self.lam("inr", m_inr, self.lam("h", self.bvar(3), self.app(self.bvar(1), self.bvar(0)))),
                    ),
                ),
            ),
        )
        on, inl, inr, rn = self.name("Or"), self.name("Or.inl"), self.name("Or.inr"), self.name("Or.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [on],
                                "ctors": [inl, inr],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": on,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 2,
                                "type": or_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": on,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": inl,
                                "numFields": 1,
                                "numParams": 2,
                                "type": inl_ty,
                            },
                            {
                                "cidx": 1,
                                "induct": on,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": inr,
                                "numFields": 1,
                                "numParams": 2,
                                "type": inr_ty,
                            },
                        ],
                        "recs": [
                            {
                                "all": [on],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 2,
                                "numMotives": 1,
                                "numParams": 2,
                                "rules": [
                                    {"ctor": inl, "nfields": 1, "rhs": rhs_inl},
                                    {"ctor": inr, "nfields": 1, "rhs": rhs_inr},
                                ],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_bool(self):
        if "Bool" in self._declared:
            return
        self._declared.add("Bool")
        u = self.lparam("u")
        bc = self.const("Bool")
        fc = self.const("Bool.false")
        tc = self.const("Bool.true")
        motive_ty = self.forall("t", bc, self.sort(u))
        m_f = self.app(self.bvar(0), fc)
        m_t = self.app(self.bvar(1), tc)
        rec_ty = self.forall(
            "motive",
            motive_ty,
            self.forall(
                "false",
                m_f,
                self.forall(
                    "true",
                    m_t,
                    self.forall("t", bc, self.app(self.bvar(3), self.bvar(0))),
                ),
            ),
            "implicit",
        )
        rhs_f = self.lam("motive", motive_ty, self.lam("false", m_f, self.lam("true", m_t, self.bvar(1))))
        rhs_t = self.lam("motive", motive_ty, self.lam("false", m_f, self.lam("true", m_t, self.bvar(0))))
        bn, fn, tn, rn = self.name("Bool"), self.name("Bool.false"), self.name("Bool.true"), self.name("Bool.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [bn],
                                "ctors": [fn, tn],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": bn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 0,
                                "type": self.type0(),
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": bn,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": fn,
                                "numFields": 0,
                                "numParams": 0,
                                "type": bc,
                            },
                            {
                                "cidx": 1,
                                "induct": bn,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": tn,
                                "numFields": 0,
                                "numParams": 0,
                                "type": bc,
                            },
                        ],
                        "recs": [
                            {
                                "all": [bn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 2,
                                "numMotives": 1,
                                "numParams": 0,
                                "rules": [
                                    {"ctor": fn, "nfields": 0, "rhs": rhs_f},
                                    {"ctor": tn, "nfields": 0, "rhs": rhs_t},
                                ],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_nat(self):
        if "Nat" in self._declared:
            return
        self._declared.add("Nat")
        u = self.lparam("u")
        nc = self.const("Nat")
        zc = self.const("Nat.zero")
        sc = self.const("Nat.succ")
        succ_ty = self.forall("n", nc, nc)
        motive_ty = self.forall("t", nc, self.sort(u))
        m_z = self.app(self.bvar(0), zc)
        # under motive(#1), zero(#0)
        m_s = self.forall(
            "n",
            nc,
            self.forall(
                "ih",
                self.app(self.bvar(2), self.bvar(0)),
                self.app(self.bvar(3), self.app(sc, self.bvar(1))),
            ),
        )
        rec_ty = self.forall(
            "motive",
            motive_ty,
            self.forall(
                "zero",
                m_z,
                self.forall(
                    "succ",
                    m_s,
                    self.forall("t", nc, self.app(self.bvar(3), self.bvar(0))),
                ),
            ),
            "implicit",
        )
        rhs_z = self.lam("motive", motive_ty, self.lam("zero", m_z, self.lam("succ", m_s, self.bvar(1))))
        # under motive(#3), zero(#2), succ(#1), n(#0): succ n (Nat.rec motive zero succ n)
        rec_app = self.apps(self.const("Nat.rec", [u]), self.bvar(3), self.bvar(2), self.bvar(1), self.bvar(0))
        rhs_s = self.lam(
            "motive",
            motive_ty,
            self.lam(
                "zero",
                m_z,
                self.lam("succ", m_s, self.lam("n", nc, self.apps(self.bvar(1), self.bvar(0), rec_app))),
            ),
        )
        nn, zn, sn, rn = self.name("Nat"), self.name("Nat.zero"), self.name("Nat.succ"), self.name("Nat.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [nn],
                                "ctors": [zn, sn],
                                "isRec": True,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": nn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 0,
                                "type": self.type0(),
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": nn,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": zn,
                                "numFields": 0,
                                "numParams": 0,
                                "type": nc,
                            },
                            {
                                "cidx": 1,
                                "induct": nn,
                                "isUnsafe": False,
                                "levelParams": [],
                                "name": sn,
                                "numFields": 1,
                                "numParams": 0,
                                "type": succ_ty,
                            },
                        ],
                        "recs": [
                            {
                                "all": [nn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 2,
                                "numMotives": 1,
                                "numParams": 0,
                                "rules": [
                                    {"ctor": zn, "nfields": 0, "rhs": rhs_z},
                                    {"ctor": sn, "nfields": 1, "rhs": rhs_s},
                                ],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_nat_add(self):
        self.ensure_nat()
        if "Nat.add" in self._declared:
            return
        nc = self.const("Nat")
        ty = self.forall("a", nc, self.forall("b", nc, nc))
        # fun a b => Nat.rec (fun _ => Nat) a (fun _ ih => Nat.succ ih) b
        body = self.lam(
            "a",
            nc,
            self.lam(
                "b",
                nc,
                self.apps(
                    self.const("Nat.rec", [self.lsucc(self.lzero())]),
                    self.lam("_", nc, nc),
                    self.bvar(1),
                    self.lam("_", nc, self.lam("ih", nc, self.app(self.const("Nat.succ"), self.bvar(0)))),
                    self.bvar(0),
                ),
            ),
        )
        self.add_def("Nat.add", ty, body)

    def ensure_prod(self):
        if "Prod" in self._declared:
            return
        self._declared.add("Prod")
        u, v, w = self.lparam("u"), self.lparam("v"), self.lparam("u_1")
        su, sv = self.lsucc(u), self.lsucc(v)
        sm = self.lmax(su, sv)
        prod_ty = self.forall("α", self.sort(su), self.forall("β", self.sort(sv), self.sort(sm)))
        mk_ty = self.forall(
            "α",
            self.sort(su),
            self.forall(
                "β",
                self.sort(sv),
                self.forall(
                    "fst",
                    self.bvar(1),
                    self.forall(
                        "snd",
                        self.bvar(1),
                        self.apps(self.const("Prod", [u, v]), self.bvar(3), self.bvar(2)),
                    ),
                ),
            ),
            "implicit",
        )
        motive_ty = self.forall(
            "t", self.apps(self.const("Prod", [u, v]), self.bvar(1), self.bvar(0)), self.sort(w)
        )
        minor_ty = self.forall(
            "fst",
            self.bvar(2),
            self.forall(
                "snd",
                self.bvar(2),
                self.app(
                    self.bvar(2),
                    self.apps(self.const("Prod.mk", [u, v]), self.bvar(4), self.bvar(3), self.bvar(1), self.bvar(0)),
                ),
            ),
        )
        rec_ty = self.forall(
            "α",
            self.sort(su),
            self.forall(
                "β",
                self.sort(sv),
                self.forall(
                    "motive",
                    motive_ty,
                    self.forall(
                        "mk",
                        minor_ty,
                        self.forall(
                            "t",
                            self.apps(self.const("Prod", [u, v]), self.bvar(3), self.bvar(2)),
                            self.app(self.bvar(2), self.bvar(0)),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs = self.lam(
            "α",
            self.sort(su),
            self.lam(
                "β",
                self.sort(sv),
                self.lam(
                    "motive",
                    motive_ty,
                    self.lam(
                        "mk",
                        minor_ty,
                        self.lam(
                            "fst",
                            self.bvar(3),
                            self.lam("snd", self.bvar(3), self.apps(self.bvar(2), self.bvar(1), self.bvar(0))),
                        ),
                    ),
                ),
            ),
        )
        pn, mn, rn = self.name("Prod"), self.name("Prod.mk"), self.name("Prod.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [pn],
                                "ctors": [mn],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": pn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 2,
                                "type": prod_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": pn,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": mn,
                                "numFields": 2,
                                "numParams": 2,
                                "type": mk_ty,
                            }
                        ],
                        "recs": [
                            {
                                "all": [pn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u"), self.name("v")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 2,
                                "rules": [{"ctor": mn, "nfields": 2, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_pprod(self):
        if "PProd" in self._declared:
            return
        self._declared.add("PProd")
        u, v, w = self.lparam("u"), self.lparam("v"), self.lparam("u_1")
        one = self.lsucc(self.lzero())
        sm = self.lmax(self.lmax(one, u), v)
        pprod_ty = self.forall("α", self.sort(u), self.forall("β", self.sort(v), self.sort(sm)))
        mk_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "β",
                self.sort(v),
                self.forall(
                    "fst",
                    self.bvar(1),
                    self.forall(
                        "snd",
                        self.bvar(1),
                        self.apps(self.const("PProd", [u, v]), self.bvar(3), self.bvar(2)),
                    ),
                ),
            ),
            "implicit",
        )
        motive_ty = self.forall(
            "t", self.apps(self.const("PProd", [u, v]), self.bvar(1), self.bvar(0)), self.sort(w)
        )
        minor_ty = self.forall(
            "fst",
            self.bvar(2),
            self.forall(
                "snd",
                self.bvar(2),
                self.app(
                    self.bvar(2),
                    self.apps(self.const("PProd.mk", [u, v]), self.bvar(4), self.bvar(3), self.bvar(1), self.bvar(0)),
                ),
            ),
        )
        rec_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "β",
                self.sort(v),
                self.forall(
                    "motive",
                    motive_ty,
                    self.forall(
                        "mk",
                        minor_ty,
                        self.forall(
                            "t",
                            self.apps(self.const("PProd", [u, v]), self.bvar(3), self.bvar(2)),
                            self.app(self.bvar(2), self.bvar(0)),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs = self.lam(
            "α",
            self.sort(u),
            self.lam(
                "β",
                self.sort(v),
                self.lam(
                    "motive",
                    motive_ty,
                    self.lam(
                        "mk",
                        minor_ty,
                        self.lam(
                            "fst",
                            self.bvar(3),
                            self.lam("snd", self.bvar(3), self.apps(self.bvar(2), self.bvar(1), self.bvar(0))),
                        ),
                    ),
                ),
            ),
        )
        pn, mn, rn = self.name("PProd"), self.name("PProd.mk"), self.name("PProd.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [pn],
                                "ctors": [mn],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": pn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 2,
                                "type": pprod_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": pn,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": mn,
                                "numFields": 2,
                                "numParams": 2,
                                "type": mk_ty,
                            }
                        ],
                        "recs": [
                            {
                                "all": [pn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u"), self.name("v")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 2,
                                "rules": [{"ctor": mn, "nfields": 2, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_punit(self):
        if "PUnit" in self._declared:
            return
        self._declared.add("PUnit")
        u, w = self.lparam("u"), self.lparam("u_1")
        pc = self.const("PUnit", [u])
        uc = self.const("PUnit.unit", [u])
        motive_ty = self.forall("t", pc, self.sort(w))
        minor_ty = self.app(self.bvar(0), uc)
        rec_ty = self.forall(
            "motive",
            motive_ty,
            self.forall("unit", minor_ty, self.forall("t", pc, self.app(self.bvar(2), self.bvar(0)))),
            "implicit",
        )
        rhs = self.lam("motive", motive_ty, self.lam("unit", minor_ty, self.bvar(0)))
        pn, un, rn = self.name("PUnit"), self.name("PUnit.unit"), self.name("PUnit.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [pn],
                                "ctors": [un],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": pn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 0,
                                "type": self.sort(u),
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": pn,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": un,
                                "numFields": 0,
                                "numParams": 0,
                                "type": pc,
                            }
                        ],
                        "recs": [
                            {
                                "all": [pn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 0,
                                "rules": [{"ctor": un, "nfields": 0, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_box(self):
        """Universe-polymorphic non-Prop box `Box.{u} (α : Sort u) : Type u`."""
        if "Box" in self._declared:
            return
        self._declared.add("Box")
        u, w = self.lparam("u"), self.lparam("u_1")
        box_ty = self.forall("α", self.sort(u), self.sort(self.lsucc(u)))
        mk_ty = self.forall(
            "α",
            self.sort(u),
            self.forall("val", self.bvar(0), self.app(self.const("Box", [u]), self.bvar(1))),
            "implicit",
        )
        motive_ty = self.forall("t", self.app(self.const("Box", [u]), self.bvar(0)), self.sort(w))
        minor_ty = self.forall(
            "val",
            self.bvar(1),
            self.app(self.bvar(1), self.apps(self.const("Box.mk", [u]), self.bvar(2), self.bvar(0))),
        )
        rec_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "motive",
                motive_ty,
                self.forall(
                    "mk",
                    minor_ty,
                    self.forall("t", self.app(self.const("Box", [u]), self.bvar(2)), self.app(self.bvar(2), self.bvar(0))),
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs = self.lam(
            "α",
            self.sort(u),
            self.lam(
                "motive",
                motive_ty,
                self.lam(
                    "mk",
                    minor_ty,
                    self.lam("val", self.bvar(2), self.app(self.bvar(1), self.bvar(0))),
                ),
            ),
        )
        bn, mn, rn = self.name("Box"), self.name("Box.mk"), self.name("Box.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [bn],
                                "ctors": [mn],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": bn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 1,
                                "type": box_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": bn,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": mn,
                                "numFields": 1,
                                "numParams": 1,
                                "type": mk_ty,
                            }
                        ],
                        "recs": [
                            {
                                "all": [bn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 1,
                                "rules": [{"ctor": mn, "nfields": 1, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_psigma(self):
        if "PSigma" in self._declared:
            return
        self._declared.add("PSigma")
        u, v, w = self.lparam("u"), self.lparam("v"), self.lparam("u_1")
        one = self.lsucc(self.lzero())
        sm = self.lmax(self.lmax(one, u), v)
        beta_ty = self.forall("a", self.bvar(0), self.sort(v))
        ps_ty = self.forall("α", self.sort(u), self.forall("β", beta_ty, self.sort(sm)))
        mk_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "β",
                beta_ty,
                self.forall(
                    "fst",
                    self.bvar(1),
                    self.forall(
                        "snd",
                        self.app(self.bvar(1), self.bvar(0)),
                        self.apps(self.const("PSigma", [u, v]), self.bvar(3), self.bvar(2)),
                    ),
                ),
            ),
            "implicit",
        )
        motive_ty = self.forall(
            "t", self.apps(self.const("PSigma", [u, v]), self.bvar(1), self.bvar(0)), self.sort(w)
        )
        minor_ty = self.forall(
            "fst",
            self.bvar(2),
            self.forall(
                "snd",
                self.app(self.bvar(2), self.bvar(0)),
                self.app(
                    self.bvar(2),
                    self.apps(
                        self.const("PSigma.mk", [u, v]), self.bvar(4), self.bvar(3), self.bvar(1), self.bvar(0)
                    ),
                ),
            ),
        )
        rec_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "β",
                beta_ty,
                self.forall(
                    "motive",
                    motive_ty,
                    self.forall(
                        "mk",
                        minor_ty,
                        self.forall(
                            "t",
                            self.apps(self.const("PSigma", [u, v]), self.bvar(3), self.bvar(2)),
                            self.app(self.bvar(2), self.bvar(0)),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs = self.lam(
            "α",
            self.sort(u),
            self.lam(
                "β",
                beta_ty,
                self.lam(
                    "motive",
                    motive_ty,
                    self.lam(
                        "mk",
                        minor_ty,
                        self.lam(
                            "fst",
                            self.bvar(3),
                            self.lam(
                                "snd",
                                self.app(self.bvar(3), self.bvar(0)),
                                self.apps(self.bvar(2), self.bvar(1), self.bvar(0)),
                            ),
                        ),
                    ),
                ),
            ),
        )
        pn, mn, rn = self.name("PSigma"), self.name("PSigma.mk"), self.name("PSigma.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [pn],
                                "ctors": [mn],
                                "isRec": False,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": pn,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 2,
                                "type": ps_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": pn,
                                "isUnsafe": False,
                                "levelParams": [self.name("u"), self.name("v")],
                                "name": mn,
                                "numFields": 2,
                                "numParams": 2,
                                "type": mk_ty,
                            }
                        ],
                        "recs": [
                            {
                                "all": [pn],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u"), self.name("v")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 1,
                                "numMotives": 1,
                                "numParams": 2,
                                "rules": [{"ctor": mn, "nfields": 2, "rhs": rhs}],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_list(self):
        if "List" in self._declared:
            return
        self._declared.add("List")
        u, w = self.lparam("u"), self.lparam("u_1")
        su = self.lsucc(u)
        list_ty = self.forall("α", self.sort(su), self.sort(su))
        nil_ty = self.forall("α", self.sort(su), self.app(self.const("List", [u]), self.bvar(0)), "implicit")
        cons_ty = self.forall(
            "α",
            self.sort(su),
            self.forall(
                "head",
                self.bvar(0),
                self.forall(
                    "tail",
                    self.app(self.const("List", [u]), self.bvar(1)),
                    self.app(self.const("List", [u]), self.bvar(2)),
                ),
            ),
            "implicit",
        )
        motive_ty = self.forall("t", self.app(self.const("List", [u]), self.bvar(0)), self.sort(w))
        m_nil = self.app(self.bvar(0), self.app(self.const("List.nil", [u]), self.bvar(1)))
        # under α(#2), motive(#1), nil(#0)
        m_cons = self.forall(
            "head",
            self.bvar(2),
            self.forall(
                "tail",
                self.app(self.const("List", [u]), self.bvar(3)),
                self.forall(
                    "ih",
                    self.app(self.bvar(3), self.bvar(0)),
                    self.app(
                        self.bvar(4),
                        self.apps(self.const("List.cons", [u]), self.bvar(5), self.bvar(2), self.bvar(1)),
                    ),
                ),
            ),
        )
        rec_ty = self.forall(
            "α",
            self.sort(su),
            self.forall(
                "motive",
                motive_ty,
                self.forall(
                    "nil",
                    m_nil,
                    self.forall(
                        "cons",
                        m_cons,
                        self.forall(
                            "t",
                            self.app(self.const("List", [u]), self.bvar(3)),
                            self.app(self.bvar(3), self.bvar(0)),
                        ),
                    ),
                ),
                "implicit",
            ),
            "implicit",
        )
        rhs_nil = self.lam(
            "α",
            self.sort(su),
            self.lam("motive", motive_ty, self.lam("nil", m_nil, self.lam("cons", m_cons, self.bvar(1)))),
        )
        # under α(#5), motive(#4), nil(#3), cons(#2), head(#1), tail(#0)
        rec_ih = self.apps(
            self.const("List.rec", [w, u]), self.bvar(5), self.bvar(4), self.bvar(3), self.bvar(2), self.bvar(0)
        )
        rhs_cons = self.lam(
            "α",
            self.sort(su),
            self.lam(
                "motive",
                motive_ty,
                self.lam(
                    "nil",
                    m_nil,
                    self.lam(
                        "cons",
                        m_cons,
                        self.lam(
                            "head",
                            self.bvar(3),
                            self.lam(
                                "tail",
                                self.app(self.const("List", [u]), self.bvar(4)),
                                self.apps(self.bvar(2), self.bvar(1), self.bvar(0), rec_ih),
                            ),
                        ),
                    ),
                ),
            ),
        )
        ln, nn, cn, rn = self.name("List"), self.name("List.nil"), self.name("List.cons"), self.name("List.rec")
        self.lines.append(
            json.dumps(
                {
                    "inductive": {
                        "types": [
                            {
                                "all": [ln],
                                "ctors": [nn, cn],
                                "isRec": True,
                                "isReflexive": False,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": ln,
                                "numIndices": 0,
                                "numNested": 0,
                                "numParams": 1,
                                "type": list_ty,
                            }
                        ],
                        "ctors": [
                            {
                                "cidx": 0,
                                "induct": ln,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": nn,
                                "numFields": 0,
                                "numParams": 1,
                                "type": nil_ty,
                            },
                            {
                                "cidx": 1,
                                "induct": ln,
                                "isUnsafe": False,
                                "levelParams": [self.name("u")],
                                "name": cn,
                                "numFields": 2,
                                "numParams": 1,
                                "type": cons_ty,
                            },
                        ],
                        "recs": [
                            {
                                "all": [ln],
                                "isUnsafe": False,
                                "k": False,
                                "levelParams": [self.name("u_1"), self.name("u")],
                                "name": rn,
                                "numIndices": 0,
                                "numMinors": 2,
                                "numMotives": 1,
                                "numParams": 1,
                                "rules": [
                                    {"ctor": nn, "nfields": 0, "rhs": rhs_nil},
                                    {"ctor": cn, "nfields": 2, "rhs": rhs_cons},
                                ],
                                "type": rec_ty,
                            }
                        ],
                    }
                },
                separators=(",", ":"),
            )
        )

    def ensure_quot(self):
        self.ensure_eq()
        if "Quot" in self._declared:
            return
        self._declared.add("Quot")
        u, v = self.lparam("u"), self.lparam("v")
        rel_ty = self.forall("a", self.bvar(0), self.forall("b", self.bvar(1), self.prop()))
        quot_ty = self.forall("α", self.sort(u), self.forall("r", rel_ty, self.sort(u)), "implicit")
        mk_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "r",
                rel_ty,
                self.forall("a", self.bvar(1), self.apps(self.const("Quot", [u]), self.bvar(2), self.bvar(1))),
            ),
            "implicit",
        )
        # Quot.lift : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
        #             (∀ a b, r a b → f a = f b) → Quot r → β
        f_ty = self.forall("a", self.bvar(2), self.bvar(1))
        h_ty = self.forall(
            "a",
            self.bvar(3),
            self.forall(
                "b",
                self.bvar(4),
                self.forall(
                    "hr",
                    self.apps(self.bvar(4), self.bvar(1), self.bvar(0)),
                    self.apps(
                        self.const("Eq", [v]),
                        self.bvar(4),
                        self.app(self.bvar(3), self.bvar(2)),
                        self.app(self.bvar(3), self.bvar(1)),
                    ),
                ),
            ),
        )
        lift_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "r",
                rel_ty,
                self.forall(
                    "β",
                    self.sort(v),
                    self.forall(
                        "f",
                        f_ty,
                        self.forall(
                            "h",
                            h_ty,
                            self.forall(
                                "q",
                                self.apps(self.const("Quot", [u]), self.bvar(4), self.bvar(3)),
                                self.bvar(3),
                            ),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        # Quot.ind : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
        #            (∀ a, β (Quot.mk r a)) → ∀ q, β q
        ind_beta_ty = self.forall("q", self.apps(self.const("Quot", [u]), self.bvar(1), self.bvar(0)), self.prop())
        ind_mk_ty = self.forall(
            "a",
            self.bvar(2),
            self.app(self.bvar(1), self.apps(self.const("Quot.mk", [u]), self.bvar(3), self.bvar(2), self.bvar(0))),
        )
        ind_ty = self.forall(
            "α",
            self.sort(u),
            self.forall(
                "r",
                rel_ty,
                self.forall(
                    "β",
                    ind_beta_ty,
                    self.forall(
                        "mk",
                        ind_mk_ty,
                        self.forall(
                            "q",
                            self.apps(self.const("Quot", [u]), self.bvar(3), self.bvar(2)),
                            self.app(self.bvar(2), self.bvar(0)),
                        ),
                    ),
                    "implicit",
                ),
                "implicit",
            ),
            "implicit",
        )
        for kind, name, lps, ty in (
            ("type", "Quot", [self.name("u")], quot_ty),
            ("ctor", "Quot.mk", [self.name("u")], mk_ty),
            ("lift", "Quot.lift", [self.name("u"), self.name("v")], lift_ty),
            ("ind", "Quot.ind", [self.name("u")], ind_ty),
        ):
            self.lines.append(
                json.dumps(
                    {"quot": {"kind": kind, "levelParams": lps, "name": self.name(name), "type": ty}},
                    separators=(",", ":"),
                )
            )

    def eq_thm(self, tname: str, ty_lvl: int, ty: int, lhs: int, rhs: int, lparams=()):
        """Emit `thm tname : Eq.{ty_lvl} ty lhs rhs := Eq.refl.{ty_lvl} ty lhs`."""
        self.ensure_eq()
        stmt = self.apps(self.const("Eq", [ty_lvl]), ty, lhs, rhs)
        proof = self.apps(self.const("Eq.refl", [ty_lvl]), ty, lhs)
        self.add_thm(tname, stmt, proof, lparams=lparams)

    def build(self) -> str:
        return "\n".join(self.lines) + "\n"


# ---------------------------------------------------------------------------
# Priority 1: Targeted soundness & completeness boundary cases
# ---------------------------------------------------------------------------

def build_boundary_cases():
    """Return list of (name, expected_verdict, ndjson_str)."""
    cases = []

    def add(name, expected, fn):
        b = NdjsonBuilder()
        fn(b)
        cases.append((name, expected, b.build()))

    # 1. Proof irrelevance in PProd (non-Prop inductive with Prop field!)
    def c_pprod_pi_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_true(); b.ensure_or(); b.ensure_nat(); b.ensure_pprod()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
        inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
        inr = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
        pp_ty = b.apps(b.const("PProd", [zero, one]), or_tt, b.const("Nat"))
        lhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, b.const("Nat"), inl, b.nat_lit(7))
        rhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, b.const("Nat"), inr, b.nat_lit(7))
        b.eq_thm("t", one, pp_ty, lhs, rhs)

    add("pi_pprod_or_equal_nat", "accept", c_pprod_pi_ok)

    def c_pprod_pi_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_true(); b.ensure_or(); b.ensure_nat(); b.ensure_pprod()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
        inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
        inr = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
        pp_ty = b.apps(b.const("PProd", [zero, one]), or_tt, b.const("Nat"))
        lhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, b.const("Nat"), inl, b.nat_lit(7))
        rhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, b.const("Nat"), inr, b.nat_lit(8))
        b.eq_thm("t", one, pp_ty, lhs, rhs)

    add("pi_pprod_or_diff_nat_bad", "reject", c_pprod_pi_bad)

    # 2. Universe-polymorphic Box.{0} (Or True True) — non-Prop inductive with Sort u = Prop!
    def c_box_prop_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_true(); b.ensure_or(); b.ensure_box()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
        inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
        inr = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
        bty = b.app(b.const("Box", [zero]), or_tt)
        lhs = b.apps(b.const("Box.mk", [zero]), or_tt, inl)
        rhs = b.apps(b.const("Box.mk", [zero]), or_tt, inr)
        b.eq_thm("t", one, bty, lhs, rhs)

    add("pi_box_poly_prop_ok", "accept", c_box_prop_ok)

    def c_box_bool_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_bool(); b.ensure_box()
        one, two = b.lsucc(b.lzero()), b.lsucc(b.lsucc(b.lzero()))
        bty = b.app(b.const("Box", [one]), b.const("Bool"))
        lhs = b.apps(b.const("Box.mk", [one]), b.const("Bool"), b.const("Bool.true"))
        rhs = b.apps(b.const("Box.mk", [one]), b.const("Bool"), b.const("Bool.false"))
        b.eq_thm("t", two, bty, lhs, rhs)

    add("pi_box_poly_bool_bad", "reject", c_box_bool_bad)

    # 3. Dependent PSigma proof irrelevance (accept & reject)
    def c_psigma_pi_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_true(); b.ensure_or(); b.ensure_nat_add(); b.ensure_psigma()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
        pred = b.lam("_", b.const("Nat"), or_tt)
        inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
        inr = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
        pty = b.apps(b.const("PSigma", [one, zero]), b.const("Nat"), pred)
        lhs = b.apps(b.const("PSigma.mk", [one, zero]), b.const("Nat"), pred, b.apps(b.const("Nat.add"), b.nat_lit(2), b.nat_lit(3)), inl)
        rhs = b.apps(b.const("PSigma.mk", [one, zero]), b.const("Nat"), pred, b.nat_lit(5), inr)
        b.eq_thm("t", one, pty, lhs, rhs)

    add("dep_psigma_pi_ok", "accept", c_psigma_pi_ok)

    def c_psigma_pi_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_true(); b.ensure_or(); b.ensure_nat(); b.ensure_psigma()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
        pred = b.lam("_", b.const("Nat"), or_tt)
        inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
        pty = b.apps(b.const("PSigma", [one, zero]), b.const("Nat"), pred)
        lhs = b.apps(b.const("PSigma.mk", [one, zero]), b.const("Nat"), pred, b.nat_lit(5), inl)
        rhs = b.apps(b.const("PSigma.mk", [one, zero]), b.const("Nat"), pred, b.nat_lit(6), inl)
        b.eq_thm("t", one, pty, lhs, rhs)

    add("dep_psigma_diff_fst_bad", "reject", c_psigma_pi_bad)

    # 4. Function eta & Structure eta (accept and negative non-eta cases)
    def c_fun_eta_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        f_ty = b.forall("x", b.const("Nat"), b.const("Nat"))
        b.add_axiom("f", f_ty)
        lhs = b.lam("x", b.const("Nat"), b.app(b.const("f"), b.bvar(0)))
        b.eq_thm("t", one, f_ty, lhs, b.const("f"))

    add("eta_fun_ok", "accept", c_fun_eta_ok)

    def c_fun_eta_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        f_ty = b.forall("x", b.const("Nat"), b.const("Nat"))
        b.add_axiom("f", f_ty)
        b.add_axiom("g", f_ty)
        lhs = b.lam("x", b.const("Nat"), b.app(b.const("f"), b.bvar(0)))
        rhs = b.lam("x", b.const("Nat"), b.app(b.const("g"), b.bvar(0)))
        b.eq_thm("t", one, f_ty, lhs, rhs)

    add("eta_fun_bad", "reject", c_fun_eta_bad)

    def c_struct_eta_prod_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat(); b.ensure_prod()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        pty = b.apps(b.const("Prod", [zero, zero]), b.const("Nat"), b.const("Nat"))
        b.add_axiom("p", pty)
        lhs = b.apps(
            b.const("Prod.mk", [zero, zero]),
            b.const("Nat"),
            b.const("Nat"),
            b.proj("Prod", 0, b.const("p")),
            b.proj("Prod", 1, b.const("p")),
        )
        b.eq_thm("t", one, pty, lhs, b.const("p"))

    add("eta_struct_prod_ok", "accept", c_struct_eta_prod_ok)

    def c_struct_eta_prod_swapped_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat(); b.ensure_prod()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        pty = b.apps(b.const("Prod", [zero, zero]), b.const("Nat"), b.const("Nat"))
        b.add_axiom("p", pty)
        lhs = b.apps(
            b.const("Prod.mk", [zero, zero]),
            b.const("Nat"),
            b.const("Nat"),
            b.proj("Prod", 1, b.const("p")),
            b.proj("Prod", 0, b.const("p")),
        )
        b.eq_thm("t", one, pty, lhs, b.const("p"))

    add("eta_struct_prod_swapped_bad", "reject", c_struct_eta_prod_swapped_bad)

    def c_struct_eta_punit_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_punit()
        u = b.lparam("u")
        pty = b.const("PUnit", [u])
        b.add_axiom("x", pty, lparams=["u"])
        b.eq_thm("t", u, pty, b.const("PUnit.unit", [u]), b.const("x", [u]), lparams=["u"])

    add("eta_struct_punit_ok", "accept", c_struct_eta_punit_ok)

    def c_non_eta_bool_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_bool()
        one = b.lsucc(b.lzero())
        b.add_axiom("x", b.const("Bool"))
        b.eq_thm("t", one, b.const("Bool"), b.const("Bool.true"), b.const("x"))

    add("eta_non_struct_bool_bad", "reject", c_non_eta_bool_bad)

    # 5. Universe levels & compare_heads on inductive type formers
    def c_univ_max_comm_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_box()
        u, v = b.lparam("u"), b.lparam("v")
        uv, vu = b.lmax(u, v), b.lmax(v, u)
        s_top = b.lsucc(b.lsucc(uv))
        b.add_axiom("A", b.sort(uv), lparams=["u", "v"])
        lhs = b.app(b.const("Box", [uv]), b.const("A", [u, v]))
        rhs = b.app(b.const("Box", [vu]), b.const("A", [u, v]))
        b.eq_thm("t", s_top, b.sort(b.lsucc(uv)), lhs, rhs, lparams=["u", "v"])

    add("univ_compare_heads_max_comm_ok", "accept", c_univ_max_comm_ok)

    def c_univ_punit_param_mismatch_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_punit()
        u, v = b.lparam("u"), b.lparam("v")
        s_top = b.lsucc(b.lmax(u, v))
        # PUnit.{u} : Sort u, PUnit.{v} : Sort v — distinct universe params!
        b.eq_thm("t", s_top, b.sort(u), b.const("PUnit", [u]), b.const("PUnit", [v]), lparams=["u", "v"])

    add("univ_punit_param_mismatch_bad", "reject", c_univ_punit_param_mismatch_bad)

    def c_univ_imax_vs_max_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_punit()
        u, v = b.lparam("u"), b.lparam("v")
        im, mx = b.limax(u, v), b.lmax(u, v)
        b.eq_thm("t", b.lsucc(b.lsucc(mx)), b.sort(b.lsucc(mx)), b.sort(im), b.sort(mx), lparams=["u", "v"])

    add("univ_imax_vs_max_bad", "reject", c_univ_imax_vs_max_bad)

    def c_univ_imax_succ_eq_max_ok(b: NdjsonBuilder):
        b.ensure_eq()
        u, v = b.lparam("u"), b.lparam("v")
        sv = b.lsucc(v)
        # Type of `(a : Sort u) → Sort (v + 1)` is `Sort (imax (u + 1) (v + 2))` == `Sort (max (u + 1) (v + 2))`!
        pi_expr = b.forall("a", b.sort(u), b.sort(sv))
        mx = b.lmax(b.lsucc(u), b.lsucc(sv))
        b.add_def("t", b.sort(mx), pi_expr, lparams=["u", "v"])

    add("univ_imax_succ_eq_max_ok", "accept", c_univ_imax_succ_eq_max_ok)

    def c_univ_imax_zero_ok(b: NdjsonBuilder):
        b.ensure_eq()
        u = b.lparam("u")
        # `(a : Sort u) → (p : Prop) → Prop` has type `Sort (imax u 0)` == `Prop`!
        b.add_axiom("P", b.prop())
        pi_expr = b.forall("a", b.sort(u), b.const("P"))
        b.add_def("t", b.prop(), pi_expr, lparams=["u"])

    add("univ_imax_zero_ok", "accept", c_univ_imax_zero_ok)

    def c_univ_eq_level_mismatch_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_punit()
        u, v = b.lparam("u"), b.lparam("v")
        one = b.lsucc(b.lzero())
        lhs = b.apps(b.const("Eq", [u]), b.const("PUnit", [u]), b.const("PUnit.unit", [u]), b.const("PUnit.unit", [u]))
        rhs = b.apps(b.const("Eq", [v]), b.const("PUnit", [v]), b.const("PUnit.unit", [v]), b.const("PUnit.unit", [v]))
        b.eq_thm("t", one, b.prop(), lhs, rhs, lparams=["u", "v"])

    add("univ_eq_level_mismatch_bad", "reject", c_univ_eq_level_mismatch_bad)

    # 6. Quotient types (lift reduction, mk equality/inequality, Quot inside Prod)
    def c_quot_lift_ok(b: NdjsonBuilder):
        b.ensure_quot(); b.ensure_nat_add(); b.ensure_true()
        one = b.lsucc(b.lzero())
        nc = b.const("Nat")
        rel = b.lam("_", nc, b.lam("_", nc, b.const("True")))
        qty = b.apps(b.const("Quot", [one]), nc, rel)
        f = b.lam("x", nc, b.nat_lit(42))
        h = b.lam("a", nc, b.lam("b", nc, b.lam("_", b.const("True"), b.apps(b.const("Eq.refl", [one]), nc, b.nat_lit(42)))))
        qmk = b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(5))
        qlift = b.let("q", qty, qmk, b.apps(b.const("Quot.lift", [one, one]), nc, rel, nc, f, h, b.bvar(0)))
        b.eq_thm("t", one, nc, qlift, b.nat_lit(42))

    add("quot_lift_ok", "accept", c_quot_lift_ok)

    def c_quot_mk_defeq_ok(b: NdjsonBuilder):
        b.ensure_quot(); b.ensure_nat_add(); b.ensure_true()
        one = b.lsucc(b.lzero())
        nc = b.const("Nat")
        rel = b.lam("_", nc, b.lam("_", nc, b.const("True")))
        qty = b.apps(b.const("Quot", [one]), nc, rel)
        lhs = b.apps(b.const("Quot.mk", [one]), nc, rel, b.apps(b.const("Nat.add"), b.nat_lit(2), b.nat_lit(3)))
        rhs = b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(5))
        b.eq_thm("t", one, qty, lhs, rhs)

    add("quot_mk_defeq_ok", "accept", c_quot_mk_defeq_ok)

    def c_quot_mk_distinct_bad(b: NdjsonBuilder):
        b.ensure_quot(); b.ensure_nat(); b.ensure_true()
        one = b.lsucc(b.lzero())
        nc = b.const("Nat")
        rel = b.lam("_", nc, b.lam("_", nc, b.const("True")))
        qty = b.apps(b.const("Quot", [one]), nc, rel)
        lhs = b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(0))
        rhs = b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(1))
        b.eq_thm("t", one, qty, lhs, rhs)

    add("quot_mk_distinct_bad", "reject", c_quot_mk_distinct_bad)

    def c_quot_inside_prod_bad(b: NdjsonBuilder):
        b.ensure_quot(); b.ensure_nat(); b.ensure_true(); b.ensure_prod()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        nc = b.const("Nat")
        rel = b.lam("_", nc, b.lam("_", nc, b.const("True")))
        qty = b.apps(b.const("Quot", [one]), nc, rel)
        pty = b.apps(b.const("Prod", [zero, zero]), qty, nc)
        lhs = b.apps(
            b.const("Prod.mk", [zero, zero]), qty, nc,
            b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(0)), b.nat_lit(1),
        )
        rhs = b.apps(
            b.const("Prod.mk", [zero, zero]), qty, nc,
            b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(1)), b.nat_lit(1),
        )
        b.eq_thm("t", one, pty, lhs, rhs)

    add("quot_inside_prod_bad", "reject", c_quot_inside_prod_bad)

    # 7. Constructor parameter comparison (Eq.refl 0 vs Eq.refl 1 — 0 fields, different params!)
    def c_ctor_param_eq_refl_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat_add()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        nc = b.const("Nat")
        eq_ty = b.apps(b.const("Eq", [one]), nc, b.nat_lit(3), b.apps(b.const("Nat.add"), b.nat_lit(1), b.nat_lit(2)))
        lhs = b.apps(b.const("Eq.refl", [one]), nc, b.nat_lit(3))
        rhs = b.apps(b.const("Eq.refl", [one]), nc, b.apps(b.const("Nat.add"), b.nat_lit(1), b.nat_lit(2)))
        b.eq_thm("t", zero, eq_ty, lhs, rhs)

    add("ctor_param_eq_refl_ok", "accept", c_ctor_param_eq_refl_ok)

    def c_ctor_param_eq_refl_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        nc = b.const("Nat")
        # Ill-typed: Eq.refl 1 does not have type Eq Nat 0 0
        eq_ty = b.apps(b.const("Eq", [one]), nc, b.nat_lit(0), b.nat_lit(0))
        b.add_thm("t", eq_ty, b.apps(b.const("Eq.refl", [one]), nc, b.nat_lit(1)))

    add("ctor_param_eq_refl_bad", "reject", c_ctor_param_eq_refl_bad)

    # 8. Type-level computation inside Eq (dependent type parameter)
    def c_dep_type_bool_rec_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_bool(); b.ensure_nat()
        one, two = b.lsucc(b.lzero()), b.lsucc(b.lsucc(b.lzero()))
        ty_if = b.apps(
            b.const("Bool.rec", [two]),
            b.lam("_", b.const("Bool"), b.type0()),
            b.const("Bool"),
            b.const("Nat"),
            b.const("Bool.true"),
        )
        b.add_thm(
            "t",
            b.apps(b.const("Eq", [one]), ty_if, b.nat_lit(0), b.nat_lit(0)),
            b.apps(b.const("Eq.refl", [one]), b.const("Nat"), b.nat_lit(0)),
        )

    add("dep_type_bool_rec_ok", "accept", c_dep_type_bool_rec_ok)

    def c_dep_type_bool_rec_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_bool(); b.ensure_nat()
        one, two = b.lsucc(b.lzero()), b.lsucc(b.lsucc(b.lzero()))
        ty_if = b.apps(
            b.const("Bool.rec", [two]),
            b.lam("_", b.const("Bool"), b.type0()),
            b.const("Bool"),
            b.const("Nat"),
            b.const("Bool.false"),
        )
        b.add_thm(
            "t",
            b.apps(b.const("Eq", [one]), ty_if, b.const("Bool.true"), b.const("Bool.true")),
            b.apps(b.const("Eq.refl", [one]), b.const("Nat"), b.nat_lit(0)),
        )

    add("dep_type_bool_rec_bad", "reject", c_dep_type_bool_rec_bad)

    # 9. List & Nat.succ & BigUint closed comparison (direct fast_eval_disprove_closed coverage)
    def c_list_cons_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat_add(); b.ensure_list()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        nc = b.const("Nat")
        lty = b.app(b.const("List", [zero]), nc)
        nil = b.app(b.const("List.nil", [zero]), nc)
        lhs = b.apps(b.const("List.cons", [zero]), nc, b.apps(b.const("Nat.add"), b.nat_lit(4), b.nat_lit(5)), nil)
        rhs = b.apps(b.const("List.cons", [zero]), nc, b.nat_lit(9), nil)
        b.eq_thm("t", one, lty, lhs, rhs)

    add("ctor_list_cons_ok", "accept", c_list_cons_ok)

    def c_list_cons_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat_add(); b.ensure_list()
        zero, one = b.lzero(), b.lsucc(b.lzero())
        nc = b.const("Nat")
        lty = b.app(b.const("List", [zero]), nc)
        nil = b.app(b.const("List.nil", [zero]), nc)
        lhs = b.apps(b.const("List.cons", [zero]), nc, b.apps(b.const("Nat.add"), b.nat_lit(4), b.nat_lit(5)), nil)
        rhs = b.apps(b.const("List.cons", [zero]), nc, b.nat_lit(10), nil)
        b.eq_thm("t", one, lty, lhs, rhs)

    add("ctor_list_cons_bad", "reject", c_list_cons_bad)

    def c_nat_succ_lit_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        b.eq_thm("t", one, b.const("Nat"), b.app(b.const("Nat.succ"), b.nat_lit(0)), b.nat_lit(1))

    add("nat_succ_lit_ok", "accept", c_nat_succ_lit_ok)

    def c_nat_succ_lit_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        b.eq_thm("t", one, b.const("Nat"), b.app(b.const("Nat.succ"), b.nat_lit(0)), b.nat_lit(2))

    add("nat_succ_lit_bad", "reject", c_nat_succ_lit_bad)

    def c_bignat_ok(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        big = (1 << 80) + 12345
        b.eq_thm("t", one, b.const("Nat"), b.app(b.const("Nat.succ"), b.nat_lit(big)), b.nat_lit(big + 1))

    add("bignat_succ_ok", "accept", c_bignat_ok)

    def c_bignat_bad(b: NdjsonBuilder):
        b.ensure_eq(); b.ensure_nat()
        one = b.lsucc(b.lzero())
        big = (1 << 80) + 12345
        b.eq_thm("t", one, b.const("Nat"), b.app(b.const("Nat.succ"), b.nat_lit(big)), b.nat_lit(big + 2))

    add("bignat_succ_bad", "reject", c_bignat_bad)

    return cases


# ---------------------------------------------------------------------------
# Priority 2: Property-Based Generator (well-typed + adversarial programs)
# ---------------------------------------------------------------------------

def gen_nat_expr(b: NdjsonBuilder, rng: random.Random, depth: int):
    """Return (expr_id, true_int_value) for a well-typed closed Nat expression."""
    if depth <= 0 or rng.random() < 0.35:
        kind = rng.choice(["small", "small", "zero", "succ", "big"])
        if kind == "zero":
            return b.const("Nat.zero"), 0
        if kind == "big":
            v = (1 << rng.randint(65, 90)) + rng.randint(0, 999)
            return b.nat_lit(v), v
        if kind == "succ":
            v = rng.randint(0, 8)
            e = b.nat_lit(v)
            return b.app(b.const("Nat.succ"), e), v + 1
        v = rng.randint(0, 12)
        return b.nat_lit(v), v
    op = rng.choice(["add", "let", "beta", "if_bool", "proj"])
    if op == "add":
        e1, v1 = gen_nat_expr(b, rng, depth - 1)
        e2, v2 = gen_nat_expr(b, rng, depth - 1)
        # Keep recursive Nat.add second arg small so Lean kernel stays fast.
        if v2 > 15:
            e2, v2 = b.nat_lit(v2 % 12), v2 % 12
        return b.apps(b.const("Nat.add"), e1, e2), v1 + v2
    if op == "let":
        e1, v1 = gen_nat_expr(b, rng, depth - 1)
        c = rng.randint(0, 5)
        body = b.apps(b.const("Nat.add"), b.bvar(0), b.nat_lit(c))
        return b.let("x", b.const("Nat"), e1, body), v1 + c
    if op == "beta":
        e1, v1 = gen_nat_expr(b, rng, depth - 1)
        c = rng.randint(0, 4)
        fn = b.lam("x", b.const("Nat"), b.apps(b.const("Nat.add"), b.bvar(0), b.nat_lit(c)))
        return b.app(fn, e1), v1 + c
    if op == "if_bool":
        cond = rng.choice([True, False])
        ef, vf = gen_nat_expr(b, rng, depth - 1)
        et, vt = gen_nat_expr(b, rng, depth - 1)
        one = b.lsucc(b.lzero())
        e = b.apps(
            b.const("Bool.rec", [one]),
            b.lam("_", b.const("Bool"), b.const("Nat")),
            ef,
            et,
            b.const("Bool.true" if cond else "Bool.false"),
        )
        return e, (vt if cond else vf)
    # proj on Prod Nat Nat
    e1, v1 = gen_nat_expr(b, rng, depth - 1)
    e2, v2 = gen_nat_expr(b, rng, depth - 1)
    zero = b.lzero()
    pair = b.apps(b.const("Prod.mk", [zero, zero]), b.const("Nat"), b.const("Nat"), e1, e2)
    idx = rng.choice([0, 1])
    return b.proj("Prod", idx, pair), (v1 if idx == 0 else v2)


def generate_property_case(rng: random.Random) -> str:
    """Generate a random Lean 4 NDJSON case exercising diverse kernel features."""
    b = NdjsonBuilder()
    b.ensure_eq()
    b.ensure_bool()
    b.ensure_nat_add()
    b.ensure_prod()
    b.ensure_pprod()
    b.ensure_true()
    b.ensure_or()
    b.ensure_list()
    zero, one = b.lzero(), b.lsucc(b.lzero())
    nc = b.const("Nat")

    # Emit 2-6 declarations per file so parallel chunking/scheduling is also exercised.
    n_decls = rng.randint(2, 6)
    want_bad = rng.random() < 0.40
    bad_slot = rng.randrange(n_decls) if want_bad else -1

    for i in range(n_decls):
        corrupt = (i == bad_slot)
        family = rng.choice(
            ["nat_eq", "list_eq", "pprod_pi", "prod_eta", "fun_eta", "univ", "quot", "box_pi", "psigma"]
        )
        tname = f"prop_{i}"
        if family == "nat_eq":
            e1, v1 = gen_nat_expr(b, rng, rng.randint(1, 3))
            if corrupt:
                v2 = v1 + rng.choice([1, 2, 3])
                e2 = b.nat_lit(v2)
            else:
                if rng.random() < 0.5:
                    e2 = b.nat_lit(v1)
                elif v1 > 0:
                    e2 = b.app(b.const("Nat.succ"), b.nat_lit(v1 - 1))
                else:
                    e2 = b.const("Nat.zero")
            b.eq_thm(tname, one, nc, e1, e2)
        elif family == "list_eq":
            lty = b.app(b.const("List", [zero]), nc)
            nil = b.app(b.const("List.nil", [zero]), nc)
            k = rng.randint(1, 4)
            lhs = nil
            vals = []
            for _ in range(k):
                ek, vk = gen_nat_expr(b, rng, 1)
                lhs = b.apps(b.const("List.cons", [zero]), nc, ek, lhs)
                vals.append(vk)
            if corrupt:
                if rng.random() < 0.35:
                    rhs = nil
                else:
                    pos = rng.randrange(k)
                    vals[pos] += 1
                    rhs = nil
                    for v in vals:
                        rhs = b.apps(b.const("List.cons", [zero]), nc, b.nat_lit(v), rhs)
            else:
                rhs = nil
                for v in vals:
                    rhs = b.apps(b.const("List.cons", [zero]), nc, b.nat_lit(v), rhs)
            b.eq_thm(tname, one, lty, lhs, rhs)
        elif family == "pprod_pi":
            or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
            p1 = b.apps(b.const(rng.choice(["Or.inl", "Or.inr"])), b.const("True"), b.const("True"), b.const("True.intro"))
            p2 = b.apps(b.const(rng.choice(["Or.inl", "Or.inr"])), b.const("True"), b.const("True"), b.const("True.intro"))
            e1, v1 = gen_nat_expr(b, rng, 1)
            v2 = v1 + (1 if corrupt else 0)
            pty = b.apps(b.const("PProd", [zero, one]), or_tt, nc)
            lhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, nc, p1, e1)
            rhs = b.apps(b.const("PProd.mk", [zero, one]), or_tt, nc, p2, b.nat_lit(v2))
            b.eq_thm(tname, one, pty, lhs, rhs)
        elif family == "prod_eta":
            pty = b.apps(b.const("Prod", [zero, zero]), nc, nc)
            aname = f"ax_p_{i}"
            b.add_axiom(aname, pty)
            ax = b.const(aname)
            if corrupt:
                lhs = b.apps(b.const("Prod.mk", [zero, zero]), nc, nc, b.proj("Prod", 1, ax), b.proj("Prod", 0, ax))
            else:
                lhs = b.apps(b.const("Prod.mk", [zero, zero]), nc, nc, b.proj("Prod", 0, ax), b.proj("Prod", 1, ax))
            b.eq_thm(tname, one, pty, lhs, ax)
        elif family == "fun_eta":
            fty = b.forall("x", nc, nc)
            fn1 = f"ax_f_{i}"
            b.add_axiom(fn1, fty)
            if corrupt:
                fn2 = f"ax_g_{i}"
                b.add_axiom(fn2, fty)
                lhs = b.lam("x", nc, b.app(b.const(fn1), b.bvar(0)))
                rhs = b.const(fn2)
            else:
                lhs = b.lam("x", nc, b.app(b.const(fn1), b.bvar(0)))
                rhs = b.const(fn1)
            b.eq_thm(tname, one, fty, lhs, rhs)
        elif family == "univ":
            u, v = b.lparam("u"), b.lparam("v")
            sv = b.lsucc(v)
            if corrupt:
                l1, l2 = b.limax(u, v), b.lmax(u, v)
                top = b.lsucc(b.lmax(u, v))
                b.eq_thm(tname, b.lsucc(top), b.sort(top), b.sort(l1), b.sort(l2), lparams=["u", "v"])
            else:
                pi_expr = b.forall("a", b.sort(u), b.sort(sv))
                mx = b.lmax(b.lsucc(u), b.lsucc(sv))
                b.add_def(tname, b.sort(mx), pi_expr, lparams=["u", "v"])
        elif family == "quot":
            b.ensure_quot()
            rel = b.lam("_", nc, b.lam("_", nc, b.const("True")))
            qty = b.apps(b.const("Quot", [one]), nc, rel)
            e1, v1 = gen_nat_expr(b, rng, 1)
            if corrupt:
                lhs = b.apps(b.const("Quot.mk", [one]), nc, rel, e1)
                rhs = b.apps(b.const("Quot.mk", [one]), nc, rel, b.nat_lit(v1 + 1))
                b.eq_thm(tname, one, qty, lhs, rhs)
            else:
                c = rng.randint(0, 20)
                f = b.lam("x", nc, b.nat_lit(c))
                h = b.lam("a", nc, b.lam("b", nc, b.lam("_", b.const("True"), b.apps(b.const("Eq.refl", [one]), nc, b.nat_lit(c)))))
                qmk = b.apps(b.const("Quot.mk", [one]), nc, rel, e1)
                qlift = b.let("q", qty, qmk, b.apps(b.const("Quot.lift", [one, one]), nc, rel, nc, f, h, b.bvar(0)))
                b.eq_thm(tname, one, nc, qlift, b.nat_lit(c))
        elif family == "box_pi":
            b.ensure_box()
            or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
            if corrupt:
                bty = b.app(b.const("Box", [one]), b.const("Bool"))
                lhs = b.apps(b.const("Box.mk", [one]), b.const("Bool"), b.const("Bool.true"))
                rhs = b.apps(b.const("Box.mk", [one]), b.const("Bool"), b.const("Bool.false"))
                b.eq_thm(tname, b.lsucc(one), bty, lhs, rhs)
            else:
                inl = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
                inr = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
                bty = b.app(b.const("Box", [zero]), or_tt)
                lhs = b.apps(b.const("Box.mk", [zero]), or_tt, inl)
                rhs = b.apps(b.const("Box.mk", [zero]), or_tt, inr)
                b.eq_thm(tname, one, bty, lhs, rhs)
        else:  # psigma
            b.ensure_psigma()
            or_tt = b.apps(b.const("Or"), b.const("True"), b.const("True"))
            pred = b.lam("_", nc, or_tt)
            p1 = b.apps(b.const("Or.inl"), b.const("True"), b.const("True"), b.const("True.intro"))
            p2 = b.apps(b.const("Or.inr"), b.const("True"), b.const("True"), b.const("True.intro"))
            e1, v1 = gen_nat_expr(b, rng, 1)
            v2 = v1 + (1 if corrupt else 0)
            pty = b.apps(b.const("PSigma", [one, zero]), nc, pred)
            lhs = b.apps(b.const("PSigma.mk", [one, zero]), nc, pred, e1, p1)
            rhs = b.apps(b.const("PSigma.mk", [one, zero]), nc, pred, b.nat_lit(v2), p2)
            b.eq_thm(tname, one, pty, lhs, rhs)

    return b.build()


# ---------------------------------------------------------------------------
# Rich NDJSON Mutator (16 operators over real Arena NDJSON files)
# ---------------------------------------------------------------------------

def mutate_seed_once(seed_objs: list[dict], rng: random.Random) -> tuple[str, str]:
    """Apply 1-2 random structural mutations to parsed NDJSON records."""
    objs = [json.loads(json.dumps(o)) for o in seed_objs]
    expr_idxs = [i for i, o in enumerate(objs) if "ie" in o]
    decl_idxs = [i for i, o in enumerate(objs) if any(k in o for k in ("def", "thm", "axiom", "inductive", "quot"))]
    thm_def_idxs = [i for i, o in enumerate(objs) if "thm" in o or "def" in o]
    const_idxs = [i for i, o in enumerate(objs) if "const" in o]
    nat_idxs = [i for i, o in enumerate(objs) if "natVal" in o]
    bvar_idxs = [i for i, o in enumerate(objs) if "bvar" in o]
    proj_idxs = [i for i, o in enumerate(objs) if "proj" in o]
    app_idxs = [i for i, o in enumerate(objs) if "app" in o]
    lam_idxs = [i for i, o in enumerate(objs) if "lam" in o]
    pi_idxs = [i for i, o in enumerate(objs) if "forallE" in o]
    lvl_idxs = [i for i, o in enumerate(objs) if "il" in o]
    ind_idxs = [i for i, o in enumerate(objs) if "inductive" in o]

    ops = []
    if thm_def_idxs:
        ops.extend(["swap_val_type", "replace_val_expr", "replace_type_expr", "dup_decl", "drop_lparam", "add_lparam"])
    if const_idxs:
        ops.extend(["swap_const_name", "perturb_const_us"])
    if nat_idxs:
        ops.append("perturb_nat")
    if bvar_idxs:
        ops.append("perturb_bvar")
    if proj_idxs:
        ops.append("perturb_proj")
    if app_idxs:
        ops.append("swap_app_fn_arg")
    if lam_idxs:
        ops.append("perturb_lam")
    if pi_idxs:
        ops.append("perturb_pi")
    if lvl_idxs:
        ops.append("perturb_level")
    if ind_idxs:
        ops.append("perturb_inductive")
    if len(decl_idxs) >= 2:
        ops.append("swap_decl_order")

    if not ops:
        return "noop", "\n".join(json.dumps(o, separators=(",", ":")) for o in objs) + "\n"

    chosen_tags = []
    for _ in range(rng.choice([1, 1, 2])):
        expr_idxs = [i for i, o in enumerate(objs) if "ie" in o]
        decl_idxs = [i for i, o in enumerate(objs) if any(k in o for k in ("def", "thm", "axiom", "inductive", "quot"))]
        thm_def_idxs = [i for i, o in enumerate(objs) if "thm" in o or "def" in o]
        const_idxs = [i for i, o in enumerate(objs) if "const" in o]
        nat_idxs = [i for i, o in enumerate(objs) if "natVal" in o]
        bvar_idxs = [i for i, o in enumerate(objs) if "bvar" in o]
        proj_idxs = [i for i, o in enumerate(objs) if "proj" in o]
        app_idxs = [i for i, o in enumerate(objs) if "app" in o]
        lam_idxs = [i for i, o in enumerate(objs) if "lam" in o]
        pi_idxs = [i for i, o in enumerate(objs) if "forallE" in o]
        lvl_idxs = [i for i, o in enumerate(objs) if "il" in o]
        ind_idxs = [i for i, o in enumerate(objs) if "inductive" in o]
        op = rng.choice(ops)
        chosen_tags.append(op)
        if op == "swap_val_type" and thm_def_idxs:
            i = rng.choice(thm_def_idxs)
            k = "thm" if "thm" in objs[i] else "def"
            objs[i][k]["type"], objs[i][k]["value"] = objs[i][k]["value"], objs[i][k]["type"]
        elif op == "replace_val_expr" and thm_def_idxs and expr_idxs:
            i = rng.choice(thm_def_idxs)
            k = "thm" if "thm" in objs[i] else "def"
            earlier = [objs[j]["ie"] for j in expr_idxs if j < i]
            if earlier:
                objs[i][k]["value"] = rng.choice(earlier)
        elif op == "replace_type_expr" and thm_def_idxs and expr_idxs:
            i = rng.choice(thm_def_idxs)
            k = "thm" if "thm" in objs[i] else "def"
            earlier = [objs[j]["ie"] for j in expr_idxs if j < i]
            if earlier:
                objs[i][k]["type"] = rng.choice(earlier)
        elif op == "dup_decl" and thm_def_idxs:
            i = rng.choice(thm_def_idxs)
            objs.append(json.loads(json.dumps(objs[i])))
        elif op == "drop_lparam" and thm_def_idxs:
            with_lp = [i for i in thm_def_idxs if objs[i]["thm" if "thm" in objs[i] else "def"].get("levelParams")]
            if with_lp:
                i = rng.choice(with_lp)
                k = "thm" if "thm" in objs[i] else "def"
                objs[i][k]["levelParams"] = objs[i][k]["levelParams"][:-1]
        elif op == "add_lparam" and thm_def_idxs:
            i = rng.choice(thm_def_idxs)
            k = "thm" if "thm" in objs[i] else "def"
            lp = objs[i][k].get("levelParams", [])
            objs[i][k]["levelParams"] = lp + ([lp[0]] if lp else [1])
        elif op == "swap_const_name" and len(const_idxs) >= 2:
            a, c = rng.sample(const_idxs, 2)
            objs[a]["const"]["name"] = objs[c]["const"]["name"]
        elif op == "perturb_const_us" and const_idxs:
            i = rng.choice(const_idxs)
            us = list(objs[i]["const"]["us"])
            if us:
                if rng.random() < 0.5:
                    us[rng.randrange(len(us))] = 0
                else:
                    us.pop()
            else:
                us.append(0)
            objs[i]["const"]["us"] = us
        elif op == "perturb_nat" and nat_idxs:
            i = rng.choice(nat_idxs)
            cur = int(objs[i]["natVal"])
            objs[i]["natVal"] = str(rng.choice([cur + 1, max(0, cur - 1), 0, (1 << 70) + 1]))
        elif op == "perturb_bvar" and bvar_idxs:
            i = rng.choice(bvar_idxs)
            cur = objs[i]["bvar"]
            objs[i]["bvar"] = max(0, cur + rng.choice([-1, 1, 2]))
        elif op == "perturb_proj" and proj_idxs:
            i = rng.choice(proj_idxs)
            objs[i]["proj"]["idx"] = objs[i]["proj"]["idx"] + 1
        elif op == "swap_app_fn_arg" and app_idxs:
            i = rng.choice(app_idxs)
            objs[i]["app"]["fn"], objs[i]["app"]["arg"] = objs[i]["app"]["arg"], objs[i]["app"]["fn"]
        elif op == "perturb_lam" and lam_idxs and expr_idxs:
            i = rng.choice(lam_idxs)
            earlier = [objs[j]["ie"] for j in expr_idxs if j < i]
            if earlier:
                field = rng.choice(["type", "body"])
                objs[i]["lam"][field] = rng.choice(earlier)
        elif op == "perturb_pi" and pi_idxs and expr_idxs:
            i = rng.choice(pi_idxs)
            earlier = [objs[j]["ie"] for j in expr_idxs if j < i]
            if earlier:
                field = rng.choice(["type", "body"])
                objs[i]["forallE"][field] = rng.choice(earlier)
        elif op == "perturb_level" and lvl_idxs:
            i = rng.choice(lvl_idxs)
            o = objs[i]
            if "succ" in o:
                o["succ"] = 0
            elif "max" in o:
                o["imax"] = o.pop("max")
            elif "imax" in o:
                o["max"] = o.pop("imax")
        elif op == "perturb_inductive" and ind_idxs:
            i = rng.choice(ind_idxs)
            ind = objs[i]["inductive"]
            choice = rng.choice(["k", "isUnsafe", "numParams", "cidx"])
            if choice == "k" and ind.get("recs"):
                ind["recs"][0]["k"] = not ind["recs"][0].get("k", False)
            elif choice == "isUnsafe" and ind.get("types"):
                ind["types"][0]["isUnsafe"] = not ind["types"][0].get("isUnsafe", False)
            elif choice == "numParams" and ind.get("types"):
                ind["types"][0]["numParams"] = ind["types"][0].get("numParams", 0) + 1
            elif choice == "cidx" and ind.get("ctors"):
                ind["ctors"][0]["cidx"] = ind["ctors"][0].get("cidx", 0) + 1
        elif op == "swap_decl_order" and len(decl_idxs) >= 2:
            a, c = sorted(rng.sample(decl_idxs, 2))
            objs[a], objs[c] = objs[c], objs[a]

    return "+".join(chosen_tags), "\n".join(json.dumps(o, separators=(",", ":")) for o in objs) + "\n"


# ---------------------------------------------------------------------------
# Runner & Automatic Delta-Shrinker
# ---------------------------------------------------------------------------

def run_checker(cmd: list[str], path: Path, env_overrides: dict[str, str], timeout: float):
    env = os.environ.copy()
    for k in list(env):
        if k.startswith("AITP_"):
            del env[k]
    env.update(env_overrides)
    try:
        proc = subprocess.run(
            cmd + [str(path)],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            text=True,
        )
        if proc.returncode == 0:
            v = "accept"
        elif proc.returncode == 1:
            v = "reject"
        elif proc.returncode == 2:
            v = "decline"
        else:
            v = f"crash({proc.returncode})"
        tail = (proc.stderr.strip().splitlines()[-1:] or proc.stdout.strip().splitlines()[-1:] or [""])[0]
        return v, tail
    except subprocess.TimeoutExpired:
        return "timeout", "timeout"


def random_aitp_env(rng: random.Random) -> dict[str, str]:
    env = {
        "AITP_GC_LIMIT": str(rng.choice([1, 64, 256, 512, 4096, 65536])),
        "AITP_THREADS": str(rng.choice([1, 2, 4, 8, 12])),
        "AITP_FORCE_WORKERS": rng.choice(["0", "1"]),
        "AITP_CHUNK_SIZE": str(rng.choice([1, 2, 4, 8, 16])),
        "AITP_FAST_SCAN": rng.choice(["0", "1", "1", "1"]),
        "AITP_SESSION_NODES": rng.choice(["0", "4000000"]),
    }
    mode = rng.choice(["optimized", "optimized", "optimized", "nbe", "baseline"])
    if mode == "baseline":
        env["AITP_NBE"] = "0"
        env["AITP_FAST_EVAL"] = "0"
    elif mode == "nbe":
        env["AITP_NBE"] = "1"
        env["AITP_FAST_EVAL"] = "0"
    else:
        env["AITP_NBE"] = "1"
        env["AITP_FAST_EVAL"] = "1"
    return env


def is_failure(v_aitp: str, v_ref: str) -> bool:
    if v_aitp.startswith("crash"):
        return True
    if v_aitp in ("accept", "reject") and v_ref in ("accept", "reject") and v_aitp != v_ref:
        return True
    return False


def prune_unused_records(lines: list[str]) -> list[str]:
    """Drop `in`/`il`/`ie` definitions not reachable from any remaining declaration."""
    parsed = []
    for ln in lines:
        try:
            parsed.append((ln, json.loads(ln)))
        except json.JSONDecodeError:
            parsed.append((ln, None))

    def collect_refs(obj, names, lvls, exprs):
        if isinstance(obj, dict):
            for k, v in obj.items():
                if k in ("name", "pre", "induct", "typeName", "ctor") and isinstance(v, int):
                    names.add(v)
                elif k in ("levelParams", "all", "ctors") and isinstance(v, list):
                    for x in v:
                        if isinstance(x, int):
                            names.add(x)
                elif k == "param" and isinstance(v, int):
                    names.add(v)
                elif k in ("sort", "succ") and isinstance(v, int):
                    lvls.add(v)
                elif k in ("max", "imax", "us") and isinstance(v, list):
                    for x in v:
                        if isinstance(x, int):
                            lvls.add(x)
                elif k in ("type", "value", "fn", "arg", "body", "struct", "rhs") and isinstance(v, int):
                    exprs.add(v)
                else:
                    collect_refs(v, names, lvls, exprs)
        elif isinstance(obj, list):
            for x in obj:
                collect_refs(x, names, lvls, exprs)

    names, lvls, exprs = set(), set(), set()
    by_n, by_l, by_e = {}, {}, {}
    for _, o in parsed:
        if not isinstance(o, dict):
            continue
        if "in" in o:
            by_n[o["in"]] = o
        elif "il" in o:
            by_l[o["il"]] = o
        elif "ie" in o:
            by_e[o["ie"]] = o
        elif "meta" not in o:
            collect_refs(o, names, lvls, exprs)

    changed = True
    while changed:
        changed = False
        sn, sl, se = len(names), len(lvls), len(exprs)
        for nid in list(names):
            if nid in by_n:
                collect_refs(by_n[nid], names, lvls, exprs)
        for lid in list(lvls):
            if lid in by_l:
                collect_refs(by_l[lid], names, lvls, exprs)
        for eid in list(exprs):
            if eid in by_e:
                collect_refs(by_e[eid], names, lvls, exprs)
        if (len(names), len(lvls), len(exprs)) != (sn, sl, se):
            changed = True

    out = []
    for ln, o in parsed:
        if not isinstance(o, dict) or "meta" in o:
            out.append(ln)
        elif "in" in o:
            if o["in"] in names:
                out.append(ln)
        elif "il" in o:
            if o["il"] in lvls:
                out.append(ln)
        elif "ie" in o:
            if o["ie"] in exprs:
                out.append(ln)
        else:
            out.append(ln)
    return out


def delta_shrink(
    ndjson_text: str,
    test_pred,
    max_steps: int = 80,
) -> str:
    """Delta-debugging shrinker over NDJSON declarations + table pruning."""
    lines = [ln for ln in ndjson_text.splitlines() if ln.strip()]
    best = lines
    steps = 0

    def decl_indices(ls):
        idxs = []
        for idx, ln in enumerate(ls):
            try:
                o = json.loads(ln)
                if isinstance(o, dict) and not any(k in o for k in ("meta", "in", "il", "ie")):
                    idxs.append(idx)
            except json.JSONDecodeError:
                pass
        return idxs

    # Phase 1: binary-chunk deletion over declarations (ddmin)
    n = 2
    while steps < max_steps:
        didxs = decl_indices(best)
        if len(didxs) <= 1:
            break
        n = min(n, len(didxs))
        chunk_size = max(1, len(didxs) // n)
        reduced = False
        for start in range(0, len(didxs), chunk_size):
            if steps >= max_steps:
                break
            drop = set(didxs[start : start + chunk_size])
            if len(drop) >= len(didxs):
                continue
            cand = prune_unused_records([ln for i, ln in enumerate(best) if i not in drop])
            steps += 1
            if test_pred("\n".join(cand) + "\n"):
                best = cand
                reduced = True
                n = max(2, n - 1)
                break
        if not reduced:
            if n >= len(didxs):
                break
            n = min(len(didxs), n * 2)

    # Phase 2: try pruning unused definitions alone
    pruned = prune_unused_records(best)
    if len(pruned) < len(best) and test_pred("\n".join(pruned) + "\n"):
        best = pruned

    return "\n".join(best) + "\n"


def self_test_shrinker() -> bool:
    """Verify delta_shrink minimizes a 6-declaration NDJSON down to 1 declaration."""
    b = NdjsonBuilder()
    b.ensure_eq(); b.ensure_nat()
    one = b.lsucc(b.lzero())
    for i in range(6):
        b.eq_thm(f"d_{i}", one, b.const("Nat"), b.nat_lit(i), b.nat_lit(i))
    raw = b.build()
    # Synthetic predicate: fails iff `d_3` is present.
    shrunk = delta_shrink(raw, lambda txt: '"str":"d_3"' in txt)
    raw_lines = len(raw.splitlines())
    shrunk_lines = len(shrunk.splitlines())
    ok = '"str":"d_3"' in shrunk and '"str":"d_0"' not in shrunk and shrunk_lines < raw_lines
    print(f"[self-test-shrinker] lines {raw_lines} -> {shrunk_lines} (ok={ok})")
    return ok


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", type=Path, default=Path("target/release/aitp"))
    ap.add_argument(
        "--reference",
        type=str,
        required=True,
        help="External reference checker command (e.g. 'leanchecker --from-export')",
    )
    ap.add_argument("--arena", type=Path, default=Path("target/arena"))
    ap.add_argument("--count", type=int, default=10000, help="Number of property+mutation fuzz cases")
    ap.add_argument("--boundary-only", action="store_true", help="Run only the targeted boundary suite")
    ap.add_argument("--skip-boundary", action="store_true", help="Skip the targeted boundary suite")
    ap.add_argument("--self-test-shrinker", action="store_true", help="Verify delta-shrinker and exit")
    ap.add_argument("--jobs", type=int, default=min(16, os.cpu_count() or 8))
    ap.add_argument("--timeout", type=float, default=10.0)
    ap.add_argument("--seed", type=int, default=20261211)
    ap.add_argument("--repro-dir", type=Path, default=Path("target/fuzz-repros"))
    args = ap.parse_args()

    if args.self_test_shrinker:
        return 0 if self_test_shrinker() else 1

    if not args.binary.exists():
        print(f"error: binary not found: {args.binary}", file=sys.stderr)
        return 2

    aitp_cmd = [str(args.binary)]
    ref_cmd = shlex.split(args.reference)
    failures = []
    t0 = time.monotonic()

    # ------------------------------------------------------------------
    # Suite A: Targeted soundness & completeness boundary cases (4 modes)
    # ------------------------------------------------------------------
    if not args.skip_boundary:
        bcases = build_boundary_cases()
        print(f"[Suite A] Targeted boundary tests ({len(bcases)} cases x 4 modes incl. reference)...")
        b_modes = {
            "reference": (ref_cmd, {}),
            "baseline": (aitp_cmd, {"AITP_NBE": "0", "AITP_FAST_EVAL": "0"}),
            "nbe": (aitp_cmd, {"AITP_NBE": "1", "AITP_FAST_EVAL": "0"}),
            "optimized": (aitp_cmd, {"AITP_NBE": "1", "AITP_FAST_EVAL": "1"}),
        }
        with tempfile.TemporaryDirectory(prefix="aitp-boundary-") as td:
            tdp = Path(td)
            paths = []
            for name, expected, text in bcases:
                p = tdp / f"{name}.ndjson"
                p.write_text(text, encoding="utf-8")
                paths.append((name, expected, p, text))

            def run_b(item):
                name, expected, p, text = item
                res = {}
                for m, (cmd, env) in b_modes.items():
                    res[m] = run_checker(cmd, p, env, args.timeout)
                return name, expected, res, text

            with ThreadPoolExecutor(max_workers=args.jobs) as ex:
                for name, expected, res, text in ex.map(run_b, paths):
                    verdicts = {m: v for m, (v, _) in res.items()}
                    bad = False
                    for m, (v, tail) in res.items():
                        if v != expected:
                            bad = True
                            failures.append(f"boundary:{name} [{m}]: expected {expected}, got {v} ({tail})")
                    if bad:
                        args.repro_dir.mkdir(parents=True, exist_ok=True)
                        (args.repro_dir / f"boundary_{name}.ndjson").write_text(text, encoding="utf-8")
                        print(f"  FAIL {name}: {verdicts}")
        print(f"          boundary done in {time.monotonic() - t0:.2f}s (failures so far: {len(failures)})")
        if args.boundary_only:
            if failures:
                for f in failures:
                    print("  -", f, file=sys.stderr)
                return 1
            print(f"ALL {len(bcases)} BOUNDARY CASES PASSED (100% agreement with reference)!")
            return 0

    # ------------------------------------------------------------------
    # Suite B: 10,000-case Property-Based + Mutation Differential Fuzzing
    # ------------------------------------------------------------------
    # Load small/medium real NDJSON seeds from Arena for mutation testing.
    seed_pool = []
    if args.arena.exists():
        for p in sorted((args.arena / "good").rglob("*.ndjson")):
            if p.stat().st_size <= 64 * 1024:
                try:
                    objs = [json.loads(ln) for ln in p.read_text(encoding="utf-8").splitlines() if ln.strip()]
                    if objs:
                        seed_pool.append((p.relative_to(args.arena).as_posix(), objs))
                except Exception:
                    pass
    print(
        f"[Suite B] Differential fuzzing: {args.count} cases "
        f"(property generator + {len(seed_pool)} mutation seeds, jobs={args.jobs}, seed={args.seed})..."
    )

    stats = {
        "prop": 0,
        "mut": 0,
        "accept": 0,
        "reject": 0,
        "timeout": 0,
        "decline": 0,
        "disagree": 0,
        "crash": 0,
    }

    with tempfile.TemporaryDirectory(prefix="aitp-fuzz-") as td:
        tdp = Path(td)
        # Pre-generate deterministic per-case seeds so execution is reproducible even in parallel.
        master_rng = random.Random(args.seed)
        case_seeds = [master_rng.getrandbits(64) for _ in range(args.count)]

        def run_one(idx: int):
            rng = random.Random(case_seeds[idx])
            if not seed_pool or (idx % 2 == 0):
                kind = "prop"
                tag = f"prop_{idx}"
                text = generate_property_case(rng)
            else:
                kind = "mut"
                sname, sobjs = rng.choice(seed_pool)
                mtag, text = mutate_seed_once(sobjs, rng)
                tag = f"mut_{idx}_{Path(sname).stem}_{mtag}"
            env = random_aitp_env(rng)
            fpath = tdp / f"case_{idx}.ndjson"
            fpath.write_text(text, encoding="utf-8")
            try:
                v_ref, tail_ref = run_checker(ref_cmd, fpath, {}, args.timeout)
                v_aitp, tail_aitp = run_checker(aitp_cmd, fpath, env, args.timeout)
            finally:
                try:
                    fpath.unlink()
                except OSError:
                    pass
            failed = is_failure(v_aitp, v_ref)
            return idx, kind, tag, env, v_aitp, tail_aitp, v_ref, tail_ref, (text if failed else None)

        t_fuzz = time.monotonic()
        done = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            # Submit in bounded batches so we don't allocate 10k futures at once.
            batch = max(args.jobs * 8, 64)
            for start in range(0, args.count, batch):
                futs = [ex.submit(run_one, i) for i in range(start, min(start + batch, args.count))]
                for fut in as_completed(futs):
                    idx, kind, tag, env, v_aitp, tail_aitp, v_ref, tail_ref, fail_text = fut.result()
                    done += 1
                    stats[kind] += 1
                    if v_aitp.startswith("crash"):
                        stats["crash"] += 1
                    elif v_aitp in stats:
                        stats[v_aitp] += 1
                    if fail_text is not None:
                        stats["disagree"] += 1
                        args.repro_dir.mkdir(parents=True, exist_ok=True)
                        raw_path = args.repro_dir / f"repro_{idx}_{tag[:40]}.ndjson"
                        raw_path.write_text(fail_text, encoding="utf-8")
                        meta_path = raw_path.with_suffix(".json")
                        meta_path.write_text(
                            json.dumps(
                                {
                                    "idx": idx,
                                    "tag": tag,
                                    "env": env,
                                    "aitp": [v_aitp, tail_aitp],
                                    "reference": [v_ref, tail_ref],
                                },
                                indent=2,
                            ),
                            encoding="utf-8",
                        )

                        # Automatic delta-shrinking on the saved failure!
                        def still_fails(cand_text: str) -> bool:
                            sp = tdp / f"shrink_{idx}.ndjson"
                            sp.write_text(cand_text, encoding="utf-8")
                            try:
                                vr, _ = run_checker(ref_cmd, sp, {}, args.timeout)
                                va, _ = run_checker(aitp_cmd, sp, env, args.timeout)
                            finally:
                                try:
                                    sp.unlink()
                                except OSError:
                                    pass
                            return va == v_aitp and vr == v_ref

                        shrunk = delta_shrink(fail_text, still_fails)
                        shrunk_path = raw_path.with_suffix(".shrunk.ndjson")
                        shrunk_path.write_text(shrunk, encoding="utf-8")
                        msg = (
                            f"fuzz:{tag}: aitp={v_aitp} ({tail_aitp}) vs ref={v_ref} ({tail_ref}) "
                            f"env={env} -> saved {shrunk_path} ({len(fail_text.splitlines())}->{len(shrunk.splitlines())} lines)"
                        )
                        failures.append(msg)
                        print(f"  [DISAGREEMENT] {msg}", file=sys.stderr)
                if done % 1000 < batch or done == args.count:
                    dt = time.monotonic() - t_fuzz
                    rate = done / max(dt, 1e-6)
                    print(
                        f"  progress: {done}/{args.count} ({rate:.1f}/s) | "
                        f"prop={stats['prop']} mut={stats['mut']} "
                        f"accept={stats['accept']} reject={stats['reject']} "
                        f"disagree={stats['disagree']} crash={stats['crash']}",
                        flush=True,
                    )

    total_dt = time.monotonic() - t0
    if failures:
        print(f"\nFAILED ({len(failures)} issue(s)) in {total_dt:.1f}s:", file=sys.stderr)
        for f in failures[:30]:
            print("  -", f, file=sys.stderr)
        return 1
    print(
        f"\nALL DIFFERENTIAL FUZZ CHECKS PASSED in {total_dt:.1f}s! "
        f"(total={args.count}, prop={stats['prop']}, mut={stats['mut']}, "
        f"accept={stats['accept']}, reject={stats['reject']}, "
        f"timeout={stats['timeout']}, disagree=0, crash=0)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
