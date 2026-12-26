"""Cross-check the signatures without constructing any triples of boards.
Python >= 3.10, standard library only. Pass one or more log paths.
"""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial
import re
import sys

here = Path(__file__).resolve().parent

def require(value, why):
    if not value:
        raise ValueError(why)

def counts(n):
    rows = []
    for s in (here.parent / "results" / f"full-{n}.txt").read_text().splitlines():
        require(len(s) == n*3, "invalid catalog format")
        rows.append(tuple(int(s[3*i:3*i+3],16) for i in range(n)))
    require(len(set(rows)) == len(rows), "duplicate")
    cols = [tuple(sum(((r>>j)&1)<<i for i,r in enumerate(p)) for j in range(n)) for p in rows]
    for line in rows+cols:
        require(all(0 <= a < (1<<n) and a.bit_count()==2 for a in line), "invalid line")
    half = range((n+1)//2)
    freq = {}
    for x,y in combinations_with_replacement(half,2):
        groups = {}
        for r,c in zip(rows,cols):
            groups.setdefault(r[x],Counter())[c[y]] += 1
        freq[x,y] = groups
    total, middle, weighted = 0,0,0
    bypair = Counter()
    for x,y,z in combinations_with_replacement(half,3):
        m = 6
        for a in Counter((x,y,z)).values():
            m //= factorial(a)
        m *= 2**sum(2*a!=n-1 for a in (x,y,z))
        # u denotes the two occupied positions of the common z-line.
        # v and w are positions on the y-line and x-line, respectively.
        for u, ys in freq[y,z].items():
            zs = freq[x,z].get(u,{})
            for v,p in ys.items():
                wfreq = freq[x,y].get(v,{})
                num = p*sum(q*wfreq.get(w,0) for w,q in zs.items())
                total += num
                middle += num*((u>>z)&1)
                weighted += m*num
                bypair[x,y] += num
    return len(rows),total,middle,weighted,bypair

def audit(path):
    lines = path.read_text().splitlines()
    def fields(line):
        return {k:int(v) for k,v in re.findall(r"([a-z0-9_]+)=(\d+)",line)}
    header,info = fields(lines[0]),fields(next(x for x in lines if x.startswith("matched=")))
    n = header["n"]
    size,total,middle,weighted,bypair = counts(n)
    require(header["planes"] == size and header["target"] == n*(2*n-1)+1,"bad target")
    require((total,middle,weighted)==(info["matched"],info["center"],info["weighted_matched"]),"bad total")
    reports = [fields(x) for x in lines if x.startswith("x=")]
    require(len(reports)==len(bypair),"height pairs missing")
    for r in reports:
        require(r["matched"]==bypair.pop((r["x"],r["y"])),"mismatch in one height pair")
    require(sum(r["valid"] for r in reports)==info["valid"],"3D tally")
    require(info["valid"]==sum(info[k] for k in ("pruned_z","pruned_y","pruned_x","pruned_central","unresolved")),"bookkeeping")
    require(info["unresolved"]==sum(r["unresolved"] for r in reports)==0,"unresolved")
    require(f"PASS a({n}) <= {n*(2*n-1)}" in lines,"unexpected result")
    print(f"PASS {path.name} signatures and log totals, matched={total}, occupied_center={middle}, all_heights={weighted}")

if __name__ == "__main__":
    paths = [Path(p) for p in sys.argv[1:]] or [here/f"regenerated-{n}.log" for n in range(9,13)]
    for f in paths:
        audit(f)
