# Cut a lean4export NDJSON file down to one declaration and what it depends on.
#
# Usage: extract-declaration.py [--keep-theorems] IN OUT LINE
#
# Keeps every name/level/expression record, plus only the declarations the
# declaration at LINE depends on (transitively). Theorems other than the
# target become axioms, so checking OUT re-checks just the target. Useful for
# iterating on one slow or failing declaration of a large test. With
# --keep-theorems, theorems keep their proofs (and the proofs' dependencies),
# for problems where a proof is unfolded.
from array import array
import json, sys
keep_theorems = "--keep-theorems" in sys.argv
args = [a for a in sys.argv[1:] if a != "--keep-theorems"]
src, dst, target = args[0], args[1], int(args[2])
SEED = {"Nat", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq",
        "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.pow",
        "Nat.log2", "String", "String.mk", "Char", "Char.ofNat", "List", "Eq", "Bool", "Decidable"}
# Expression references in flat int arrays indexed by expression id (up to
# three children and one constant name id, -1 for none): about 16 bytes per
# expression, so Mathlib's hundred million expressions fit in memory.
NONE = -1
kid = [array("i"), array("i"), array("i")]
const_of = array("i")
names = {}
decl_line = {}   # name id -> line
decls = {}       # line -> (kind, root expression ids)


def put(index, table, value):
    while len(table) <= index:
        table.append(NONE)
    table[index] = value


with open(src, 'rb') as f:
    for n, line in enumerate(f, 1):
        if n > target:
            break
        d = json.loads(line)
        if "in" in d:
            if "str" in d:
                pre = names.get(d["str"]["pre"], "")
                names[d["in"]] = (pre + "." if pre else "") + d["str"]["str"]
            elif "num" in d:
                pre = names.get(d["num"]["pre"], "")
                names[d["in"]] = (pre + "." if pre else "") + str(d["num"]["i"])
            continue
        if "il" in d:
            continue
        if "ie" in d:
            i = d["ie"]
            kids = []
            for k, v in d.items():
                if k == "ie":
                    continue
                if k == "const":
                    put(i, const_of, v["name"])
                elif k == "proj":
                    put(i, const_of, v["typeName"])
                    kids.append(v["struct"])
                elif isinstance(v, dict):
                    for kk in ("fn", "arg", "type", "body", "value", "struct", "expr"):
                        if kk in v and isinstance(v[kk], int):
                            kids.append(v[kk])
            for slot, child in zip(kid, kids):
                put(i, slot, child)
            continue
        kind = next(iter(d))
        if kind == "meta":
            decls[n] = ("meta", [])
            continue
        r = d[kind]
        if kind == "inductive":
            defined = [t["name"] for t in r["types"]] + [c["name"] for c in r["ctors"]] + [c["name"] for c in r["recs"]]
            roots = [t["type"] for t in r["types"]] + [c["type"] for c in r["ctors"]] + [c["type"] for c in r["recs"]]
            roots += [rule["rhs"] for c in r["recs"] for rule in c.get("rules", [])]
        elif kind == "quot":
            defined, roots = [], [r["type"]] if "type" in r else []
        else:
            defined = [r["name"]]
            roots = [r["type"]]
            if "value" in r and (kind != "thm" or n == target or keep_theorems):
                roots.append(r["value"])
        for name in defined:
            decl_line[name] = n
        decls[n] = (kind, roots)


def at(table, index):
    return table[index] if index < len(table) else NONE


by_text = {v: k for k, v in names.items() if v in SEED}
keep, stack = set(), [target]
seen = bytearray(max(len(t) for t in kid + [const_of]) + 1)
for s in SEED:
    if s in by_text and by_text[s] in decl_line:
        stack.append(decl_line[by_text[s]])
stack += [n for n, (k, _) in decls.items() if k == "quot"]
while stack:
    n = stack.pop()
    if n in keep:
        continue
    keep.add(n)
    todo = list(decls[n][1])
    while todo:
        e = todo.pop()
        if e >= len(seen) or seen[e]:
            continue
        seen[e] = 1
        for slot in kid:
            child = at(slot, e)
            if child != NONE:
                todo.append(child)
        const = at(const_of, e)
        if const != NONE and const in decl_line and decl_line[const] not in keep:
            stack.append(decl_line[const])
with open(src, 'rb') as f, open(dst, 'wb') as g:
    for n, line in enumerate(f, 1):
        if n > target:
            break
        if n not in decls or decls[n][0] == "meta":
            g.write(line)
        elif n in keep:
            if decls[n][0] == "thm" and n != target and not keep_theorems:
                r = json.loads(line)["thm"]
                line = (json.dumps({"axiom": {"isUnsafe": False, "levelParams": r["levelParams"],
                                              "name": r["name"], "type": r["type"]}}) + "\n").encode()
            g.write(line)
print(f"kept {len(keep)} of {len(decls)} declarations")
