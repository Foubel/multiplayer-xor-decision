#!/usr/bin/env python3
"""Find shortest local declaration paths in the elaborated Lean dependency graph.
The graph is a reading aid. All soundness claims require a kernel replay.
"""
from pathlib import Path
from collections import defaultdict, deque
import argparse

parser=argparse.ArgumentParser(description=__doc__)
root=Path(__file__).resolve().parents[1]
parser.add_argument('start',nargs='?',default='XG.main_results')
parser.add_argument('end',nargs='?')
parser.add_argument('--graph',type=Path,default=root/'verification/graph.tsv')
parser.add_argument('--list-modules',action='store_true')
parser.add_argument('--summary',action='store_true')
a=parser.parse_args()
modules={s.stem for s in (root/'src').glob('*.lean')}
names=set()
origins=defaultdict(set)
edges=defaultdict(set)
for line in a.graph.read_text().splitlines():
    mod,kind,name,num,*deps=line.split('\t')
    if mod not in modules:continue
    origins[name].add((mod,int(num),kind))
    names.add(name)
    edges[name].update(deps)
def label(n):
    return n+'  '+'  '.join(f'src/{m}.lean'+(':'+str(b) if b else '') for m,b,k in sorted(origins[n]))
def search(start):
    if start not in names: raise SystemExit('unknown declaration: '+start)
    q=deque([start])
    prev={start:None}
    while q:
        n=q.popleft()
        for v in sorted(edges[n] & names):
            if v not in prev:
                prev[v]=n
                q.append(v)
    return prev
def show(start,end=None):
    prev=search(start)
    if end:
        if end not in names:raise SystemExit('unknown declaration: '+end)
        if end not in prev:
            print(start,'does not use',end,'in this graph')
            return
        path=[]
        while end is not None:
            path.append(end);end=prev[end]
        print('\n'.join(map(label,reversed(path))))
    else:
        ms={m for n in prev for m,b,k in origins[n]}
        print(label(start),len(prev),'local declarations in',len(ms),'modules')
        if a.list_modules: print(' '.join(sorted(ms)))
if a.summary:
    requirements=[x.strip() for x in (root/'tools/focus.txt').read_text().splitlines() if x.strip()]
    for theorem in requirements:
        show(theorem)
    print('Public roots and locations matched', len(requirements))
    path=search('XG.lifting')
    for s in ['XG.Aug.freeTr_dim','XG.Aug.n1','XG.Aug.n2','XG.Col.plan_exists',
              'XG.Col.op_raise','XG.Grid.corrections','XG.Grid.transfer_depth','XG.SimpOps.fill']:
        if s not in path:raise SystemExit('missing proof link to '+s)
        print('Proof route via',s)
        show('XG.lifting',s)
    for rootName in ('XG.main_results','XG.lifting'):
        found=search(rootName)
        unwanted={s for s in found if s.startswith(('XG.MW.','XG.Cayley.','XG.Lat.','XG.Cyclic.','Bits.'))}
        if unwanted:raise SystemExit(str(unwanted))
        print(rootName,'independent of the five downstream namespaces')
else:
    show(a.start,a.end)

