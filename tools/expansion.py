"""Expand words of length <= 6 at two generators independently of Lean.
Positive x maps to 1+X and its inverse to 1-X+X²-X³+X⁴.
The code 5 denotes vanishing of every nonconstant term through degree four.
"""
from pathlib import Path
out=[]
for n in range(7):
    for k in range(4**n):
        f={():1}
        for _ in range(n):
            x=k%4
            k//=4
            g={}
            for a,c in f.items():
                for j in range(5-len(a) if x%2 else 2):
                    b=a+(x//2,)*j
                    if len(b)<=4:
                        g[b]=g.get(b,0)+(-1 if j%2 and x%2 else 1)*c
            f={a:c for a,c in g.items() if c}
        out.append(str(min((len(a) for a in f if a),default=5)))
if Path(__file__).with_name('liftrun-expansion.txt').read_text() != ''.join(out):
    raise ValueError('incorrect expansion oracle')
print(len(out),'integer expansions reproduced')
