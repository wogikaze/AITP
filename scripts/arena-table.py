#!/usr/bin/env python3
"""The Lean Kernel Arena's own page, with wall time and thread count added to
the Checkers table and every column of it sortable (first by mathlib wall time).

    scripts/arena-table.py        # -> target/arena/site/index.html

Run it again to refresh. The page opens from disk; links lead to the Arena."""
import json, re, urllib.request
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BASE = "https://arena.lean-lang.org/"
OUT = Path(__file__).resolve().parent.parent / "target/arena/site"


def fetch(path):
    with urllib.request.urlopen(BASE + path, timeout=60) as r:
        return r.read()


with ThreadPoolExecutor() as pool:
    page, results = pool.map(fetch, ("", "results.json"))
    page, data = page.decode(), json.loads(results)
    assets = {a for a in re.findall(r'(?:href|src)="(static/[\w./-]+)"', page) if ".." not in a}
    for name, body in zip(assets, pool.map(fetch, assets)):
        (OUT / name).parent.mkdir(parents=True, exist_ok=True)
        (OUT / name).write_bytes(body)

# No visitor statistics from a local copy.
page = re.sub(r"<script\b.*?</script>", "", page, flags=re.S)
page = re.sub(r'(href|src)="(?!static/|#|[a-z]+:)([^"]*)"', rf'\1="{BASE}\2"', page)

mathlib = {r["checker"]: r for r in data["results"]
           if r["test"] == "mathlib" and r["status"] == "accepted"}
extra = {c["name"]: {"threads": c.get("threads"),
                     "wall": mathlib.get(c["name"], {}).get("wall_time"),
                     "instructions": mathlib.get(c["name"], {}).get("instructions"),
                     "rss": mathlib.get(c["name"], {}).get("max_rss")}
         for c in data["checkers"]}

ADD = r"""<style>
.checker-summary th button{all:unset;cursor:pointer}
.checker-summary th button:focus-visible{outline:2px solid currentColor;outline-offset:2px}
.checker-summary th[aria-sort] button{text-decoration:underline;text-underline-offset:4px}
.checker-summary th[aria-sort=ascending] button::after{content:" ▲";font-size:.7em}
.checker-summary th[aria-sort=descending] button::after{content:" ▼";font-size:.7em}
</style><script>{
const X=__EXTRA__,table=document.querySelector("table.checker-summary"),[top1,top2]=table.tHead.rows,body=table.tBodies[0];
const digits=x=>x>=100?x.toFixed(0):x>=10?x.toFixed(1):x.toFixed(2);
// As the Arena prints them: three digits first, then the unit.
const time=t=>{const s=+t.toPrecision(3);return s>=6000?digits(s/3600)+"\u202fh":s>=100?digits(s/60)+"\u202fmin":s>=1?digits(s)+"\u202fs":digits(s*1000)+"\u202fms"};
const rows=[...body.rows].map((tr,i)=>({tr,i,name:tr.cells[0].textContent.trim()}));
const cell=(tag,text,title)=>{const c=document.createElement(tag);c.className="text-right";c.textContent=text;if(title)c.title=title;return c};
// Thread count before the virtual CPU time, wall time after it.
const cpu=top1.cells[top1.cells.length-2];
for(const [where,text,title] of [["before","🧵","Threads the checker declares"],["after","Wall","Measured wall clock time to process mathlib test"]]){
 const h=cell("th",text,title);h.rowSpan=2;h.style.verticalAlign="bottom";cpu[where](h)}
for(const {tr,name} of rows){const x=X[name]||{},c=tr.cells[tr.cells.length-2];
 c.before(cell("td",x.threads??"?"));c.after(cell("td",x.wall==null?"-":time(x.wall)))}
// Column of every header cell, through the two header rows.
const heads=[],sub=[...top2.cells];let col=0;
for(const h of top1.cells){if(h.colSpan>1)for(let k=0;k<h.colSpan;k++)heads.push([sub.shift(),col+k]);else heads.push([h,col]);col+=h.colSpan}
const last=col-1,raw={[last-3]:"threads",[last-2]:"instructions",[last-1]:"wall",[last]:"rss"};
const value=(r,c)=>{if(raw[c])return (X[r.name]||{})[raw[c]]??null;
 const t=r.tr.cells[c].textContent.trim();return c>5?+t||0:t||null};
let active=null,dir=1;
function sort(h,c){
 if(active!==h){active=h;dir=1}else if(dir===1)dir=-1;else active=null; // third click: the Arena's order
 for(const [x] of heads)x.removeAttribute("aria-sort");
 if(active)h.setAttribute("aria-sort",dir>0?"ascending":"descending");
 body.append(...[...rows].sort((a,b)=>{if(!active)return a.i-b.i;
  const x=value(a,c),y=value(b,c);if(x===null||y===null)return (x===null)-(y===null)||a.i-b.i;
  return dir*(typeof x==="string"?x.localeCompare(y):x-y)||a.i-b.i}).map(r=>r.tr))}
for(const [h,c] of heads){const text=h.textContent.trim();if(!text)continue;
 const b=document.createElement("button");b.type="button";b.textContent=text;b.title=(h.title?h.title+" – ":"")+"click to sort";
 b.onclick=()=>sort(h,c);h.replaceChildren(b)}
const wall=heads.find(([,c])=>c===last-1);sort(...wall);
}</script>
"""
if 'class="striped checker-summary"' not in page or "</body>" not in page:
    raise SystemExit("the Arena's page has changed: no checker-summary table")
add = ADD.replace("__EXTRA__", json.dumps(extra).replace("<", "\\u003c"))
(OUT / "index.html").write_text(page.replace("</body>", add + "</body>"))
print(OUT / "index.html", data["meta"]["timestamp"], len(extra), "checkers")
