#!/usr/bin/env python3
"""Offline, nonincremental build from a source package; CPython >= 3.11.
Run with a pinned local Mathlib checkout and populated dependency caches.
No project olean is read from the source directory. Use a fresh destination.
"""
from pathlib import Path
import argparse, concurrent.futures as cf, graphlib, hashlib, json
import standard
import os, re, shlex, shutil, subprocess as sp, sys, time, tomllib

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('mathlib',type=Path)
p.add_argument('destination',type=Path)
p.add_argument('--jobs',type=int,default=3)
p.add_argument('--checkers',action='store_true',help='export and replay the proof dependencies')
p.add_argument('--xz',action='store_true',help='also keep compressed proof terms')
args=p.parse_args()
if args.jobs < 1 or args.xz and not args.checkers: p.error('invalid options')
root=Path(__file__).resolve().parents[1]
ml=args.mathlib.resolve()
dest=args.destination.resolve()
home=dest/'project'
log=dest/'logs'
out=home/'.lake/build/lib/lean'
started=time.monotonic()
env=os.environ.copy()
for var in ['LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_HOME','MATHLIB_CACHE_DIR']:
    env.pop(var,None)
env.update(LEAN_NUM_THREADS='1',GIT_ALLOW_PROTOCOL='file',GIT_TERMINAL_PROMPT='0',
           LAKE_NO_CACHE='1',MATHLIB_NO_CACHE_ON_UPDATE='1')
def info(*s):print(*s,flush=True)
def require(cond,msg):
    if not cond: raise RuntimeError(msg)
def capture(cmd,work):
    return sp.check_output(cmd,cwd=work,env=env,stderr=sp.STDOUT,text=True).strip()
def sha(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def run(cmd,work,record,code=0):
    with record.open('w') as f:
        proc=sp.run(cmd,cwd=work,env=env,stdout=f,stderr=sp.STDOUT)
    if proc.returncode != code:
        info(record.read_text()[-2500:])
        raise RuntimeError(f'{cmd[0]} returned {proc.returncode}, expected {code}')
def stamp(paths):
    return ''.join(f'{sha(x)}  {x.relative_to(home)}\n' for x in sorted(paths))

# Freeze exactly the files needed, even when the working tree has local caches.
dest.mkdir(parents=True,exist_ok=False)
home.mkdir(); log.mkdir()
inputpaths=[]
for expr in ['src/*.lean','tests/*.lean','tools/*.py','tools/*.lean','tools/*.txt',
             'lean-toolchain','lakefile.toml','lake-manifest.json','replay.py']:
    for path in sorted(root.glob(expr)):
        require(path.is_file() and not path.is_symlink(),str(path))
        q=home/path.relative_to(root)
        q.parent.mkdir(exist_ok=True)
        shutil.copyfile(path,q)
        inputpaths.append(q)
inputs=stamp(inputpaths)
(log/'inputs.sha256').write_text(inputs)
toolchain=(home/'lean-toolchain').read_text().strip().split(':v')[-1]
version=capture(['lean','--version'],home)
require('version '+toolchain+',' in version or 'version '+toolchain+' ' in version,version)
info(version)
tools=['lean','lake']+(['leanexport','leanchecker','con-ron','nanoda_bin'] if args.checkers else [])
prefix=Path(capture(['lean','--print-prefix'],home))
# Record the binaries selected for subsequent subprocesses, including replay.py.
# Make PATH independent of the working directory of each compilation.
env['PATH']=os.pathsep.join([str(prefix/'bin')]+[str(Path(x).resolve())
    for x in env.get('PATH',os.defpath).split(os.pathsep) if x])
def toolstamp():
    result=[]
    for tool in tools:
        path=shutil.which(tool,path=env['PATH'])
        require(path is not None,'missing tool '+tool)
        result.append(f'{sha(Path(path))}  {tool}\n')
    for binary in sorted((prefix/'lib/lean').glob('*.so')):
        result.append(f'{sha(binary)}  lib/lean/{binary.name}\n')
    return ''.join(result)
toolhashes=toolstamp()
(log/'tools.sha256').write_text(toolhashes)
(log/'versions.txt').write_text(version+'\n'+capture(['lake','--version'],home)+'\n'+sys.version+'\n')

# Fresh git checkouts, sharing pinned object stores only. No fetching.
packages=home/'.lake/packages'
packages.mkdir(parents=True)
dependencies=[]
cache=None
for pkg in json.loads((home/'lake-manifest.json').read_text())['packages']:
    name=pkg['name']
    repo=ml if name=='mathlib' else ml/'.lake/packages'/name
    if not repo.exists():repo=ml.parent/name
    require(capture(['git','rev-parse','HEAD'],repo)==pkg['rev'],f'wrong dependency {name}')
    require(not capture(['git','status','--porcelain','--untracked-files=no'],repo),
            f'modified tracked dependency {name}')
    data=packages/name
    sp.run(['git','clone','--shared','-q','--no-checkout',str(repo),str(data)],env=env,check=True)
    sp.run(['git','remote','set-url','origin',pkg['url']],cwd=data,env=env,check=True)
    sp.run(['git','checkout','-q',pkg['rev']],cwd=data,env=env,check=True)
    dependencies.append(name+' '+pkg['rev']+'\n')
    cached=(repo/'.lake/build/lib/lean').resolve()
    dataout=data/'.lake/build/lib/lean'
    dataout.parent.mkdir(parents=True,exist_ok=True)
    if name=='mathlib':
        cache=cached; overlay=dataout
    elif name=='batteries':
        batcache=cached; batout=dataout
        batout.mkdir(exist_ok=True)
    elif cached.is_dir():
        dataout.symlink_to(cached,target_is_directory=True)
(log/'dependencies.txt').write_text(''.join(dependencies))
require(cache is not None and cache.is_dir(),'missing mathlib cache')
info('Pinned local sources:',len(dependencies))
env['LEAN_PATH']=capture(['lake','env','printenv','LEAN_PATH'],home)
env['LEAN_PATH']=os.pathsep.join(str((home/part).resolve()) for part in env['LEAN_PATH'].split(os.pathsep) if part)
# Complete missing Mathlib targets from the pinned sources. Keep the upstream cache read-only.
imports=re.compile(r'^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([A-Za-z0-9._]+)',re.M)
def deps(path):return set(imports.findall(path.read_text()))
sources={p.stem:p for p in (home/'src').glob('*.lean')}
requested=set().union(*(deps(x) for x in sources.values()))
requests=sorted(x for x in requested if x.startswith('Mathlib.'))
(log/'mathlib-imports.txt').write_text('\n'.join(requests)+'\n')
needed={}
def scan(mod):
    path=Path(*mod.split('.'))
    if mod in needed or (cache/path.with_suffix('.olean')).is_file(): return
    f=packages/'mathlib'/path.with_suffix('.lean')
    if not f.exists():return
    for other in sorted(deps(f)):scan(other)
    needed[mod]=path
for mod in requests:scan(mod)
for path in needed.values():(overlay/path).parent.mkdir(parents=True,exist_ok=True)
overlay.mkdir(parents=True,exist_ok=True)
def linkcache(old,new):
    for p in old.iterdir():
        q=new/p.name
        if q.exists():
            if p.is_dir():linkcache(p,q)
        else:q.symlink_to(p,target_is_directory=p.is_dir())
linkcache(cache,overlay)
(log/'upstream').mkdir()
# A partially populated local cache can lack the Bitwise import chain.
# All new objects are created in the fresh checkout, never in the cache.
batneed=[Path('Batteries/Data/Nat/Bitwise/Lemmas'),Path('Batteries/Data/Nat/Bitwise')]
for path in batneed:(batout/path).parent.mkdir(parents=True,exist_ok=True)
linkcache(batcache,batout)
for path in batneed:
    obj=(batout/path).with_suffix('.olean')
    if not obj.exists():
        require(not obj.is_symlink() and obj.parent.resolve().is_relative_to(batout),
                'invalid batteries overlay')
        info('Building supplemental target:',str(path))
        run(['lean','-j1','-o',str(obj),str(path.with_suffix('.lean'))],packages/'batteries',
            log/'upstream'/('.'.join(path.parts)+'.log'))
info('Missing Mathlib targets to compile:',len(needed))
for mod,path in needed.items():
    obj=(overlay/path).with_suffix('.olean')
    require(not obj.exists() and not obj.is_symlink()
            and obj.parent.resolve().is_relative_to(overlay),str(obj))
    run(['lean','-j1','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-o',str(obj),str(path.with_suffix('.lean'))],packages/'mathlib',
        log/'upstream'/f'{mod}.log')

# Local source checks. Verify that every compilation starts without old objects.
library=tomllib.loads((home/'lakefile.toml').read_text())['lean_lib'][0]
require(set(library['roots'])==set(sources),'Lake module list differs from src/')
require(not requested.difference(requests).difference(sources),'unknown import')
banned=re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by)\b")
for n,f in sources.items():
    require(not banned.search(f.read_text()),f'forbidden source token: {n}')
for path in map(Path,env['LEAN_PATH'].split(os.pathsep)):
    for name in sources:
        require(not (path/(name+'.olean')).exists(),f'old object: {name}')
out.mkdir(parents=True,exist_ok=True)
require(str(out.resolve()) in env['LEAN_PATH'].split(os.pathsep),'Lake output absent from search path')
graph={n:deps(f).intersection(sources) for n,f in sources.items()}
(log/'graph.json').write_text(json.dumps({n:sorted(g) for n,g in graph.items()},sort_keys=True,indent=1)+'\n')
(log/'build').mkdir()
def compile_one(n):
    f=sources[n]
    obj=out/(n+'.olean')
    t=time.monotonic()
    run(['lean','-j1','-o',str(obj),f.name],f.parent,log/'build'/(n+'.log'))
    require(obj.is_file(),f'missing output {n}')
    return n,time.monotonic()-t
todo=graphlib.TopologicalSorter(graph)
todo.prepare()
built=0
with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool, (log/'timing.tsv').open('w') as f:
    jobs=set()
    while todo.is_active():
        for name in sorted(todo.get_ready()):jobs.add(pool.submit(compile_one,name))
        finished,jobs=cf.wait(jobs,return_when=cf.FIRST_COMPLETED)
        for job in finished:
            name,dt=job.result()
            built+=1
            if built%10==0 or built==len(sources): info('Checked',built,'/',len(sources),name)
            print(name,f'{dt:.2f}',sep='\t',file=f,flush=True)
            todo.done(name)
require(built==len(sources),'incomplete build')
info(f'Fresh build succeeded, {built} modules, {time.monotonic()-started:.1f} s')
run(['lean','-j1','tests/Checks.lean'],home,log/'checks.log')
roots=(home/'tools/roots.txt').read_text().split()
mods=(home/'tools/imports.txt').read_text().split()
require(mods and len(mods)==len(set(mods)) and set(mods)<=set(sources),'invalid export modules')
for script in ['tests/Checks.lean','tools/Census.lean','tools/Graph.lean','tools/Dictionary.lean','tools/Imported.lean']:
    require(deps(home/script).intersection(sources)==set(mods),'inconsistent imports in '+script)
data=(log/'checks.log').read_text()
# Cover every non-private, non-internal theorem carried by a local module,
# including generated public equation and projection lemmas.
run(['lean','-j1','tools/Census.lean'],home,log/'census.log')
loaded=set()
reported=set()
for line in (log/'census.log').read_text().splitlines():
    p=line.split('\t')
    if len(p)<2 or p[1] not in sources:continue
    if p[0]=='module': loaded.add(p[1])
    if p[0]=='theorem':
        require(len(p)==3,'malformed census line')
        reported.add(p[2])
require(loaded==set(sources),'not imported: '+str(sorted(set(sources)-loaded)))
require(roots and len(roots)==len(set(roots)) and set(roots)==reported,
        'public theorem census mismatch: '+str(sorted(set(roots)^reported)))
info('All local modules imported:',len(loaded),'named public theorems:',len(reported))
seen={}
for a,b in re.findall(r"^'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",data,re.M):
    used=set(x.strip() for x in b.split(',') if x.strip())
    require(used <= {'propext','Quot.sound','Classical.choice'},'unexpected axiom '+a)
    require(a not in seen,'duplicate axiom report for '+a)
    seen[a]=sorted(used)
require(set(roots)==set(seen),'axiom check root mismatch '+str(set(roots)^set(seen)))
info('Standard axiom audit passed:',len(seen),'roots')
run(['lean','-j1','tools/Graph.lean'],home,log/'graph.tsv')
# Generated equation lemmas can be present in more than one local module.
graph_thms=set()
for line in (log/'graph.tsv').read_text().splitlines():
    mod,kind,name,num,*rest=line.split('\t')
    if mod not in sources:continue
    require(kind!='axiom','local axiom '+name)
    if kind=='thm':graph_thms.add(name)
require(reported<=graph_thms,'census names missing from graph: '+str(sorted(reported-graph_thms)))
focus=(home/'tools/focus.txt').read_text().split()
require(focus and len(focus)==len(set(focus)) and set(focus)<=reported,'invalid focus roots')
run([sys.executable,'-B','tools/trace.py','--summary','--graph',str(log/'graph.tsv')],home,log/'paths.log')
info('Elaborated dependency graph and focus paths recorded')
run(['lean','-j1','tools/Dictionary.lean'],home,log/'dictionary.log')
dictionary=(home/'tools/Dictionary.lean').read_text()
require(re.findall(r'^#check @(\S+)$',dictionary,re.M)==focus,'definition dictionary out of date')

def imported():
    # Resolve modules from inside the same environment as FinalResults.lean.
    # Record local and dependency objects by module name, never by machine path.
    items={}
    for line in capture(['lean','-j1','tools/Imported.lean'],home).splitlines():
        name,where=line.split('\t')
        path=(home/where).resolve()
        require(name not in items and path.is_file() and path.suffix=='.olean','import '+name)
        if name in sources:
            require(path==(out/(name+'.olean')).resolve(),'unexpected project object '+name)
        items[name]=path
    require(set(sources)<=set(items),'missing project imports')
    report=['module\tpart\tbytes\tsha256\n']
    for name,p in sorted(items.items()):
        require(not p.with_suffix('.ir').is_file() or p.with_suffix('.ir.sig').is_file(),
                f'missing IR signature for {name}')
        for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
            part=p.with_suffix(suffix)
            if part.is_file():
                report.append(f'{name}\t{suffix}\t{part.stat().st_size}\t{sha(part)}\n')
    return ''.join(report),len(items)

importstamp,nimports=imported()
(log/'objects.tsv').write_text(importstamp)
info('Imported modules with binary object hashes:',nimports)
run([sys.executable,'-B','tools/expansion.py'],home,log/'expansion.log')
info('Independent integer expansion check passed')
for test in sorted((home/'tests').glob('*.lean')):
    if test.stem=='Checks':continue
    run(['lean','-j1',str(test.relative_to(home))],home,log/(test.stem+'.log'))
    info('OK',test.name)
for label,argv,code,ans in [('yes','1 2 2 01 0,1',0,'YES'),('no','2 2 1 01 0,0 0,0',0,'NO'),
                            ('invalid','1 1 2 1 2',2,'invalid lengths or question outside alphabet'),
                            ('model','--certificate 2 2 2 01 0,1 0,1',0,
                             'YES\nlocal dimension 2\npermutations [[[0, 1], [0, 1]], [[0, 1], [1, 0]]]\n'
                             'signed support [([1, 0], 1), ([1, 1], -1)]\nsquared norm before normalization 2'),
                            ('word','--certificate 2 4 2 0001 0,0,1,1 0,1,0,1',0,
                             'NO\nlength 4\nsigned clauses [(0, false), (1, true), (3, false), (2, true)]')]:
    record=log/('cli-'+label+'.log')
    run(['lean','-j1','--run','tools/Decide.lean',*argv.split()],home,record,code)
    require(record.read_text().strip()==ans,'CLI '+label)
for label,argv,code,ans in [
    ('ternary','--certificate 1 1 1 3 1 0',0,
     'YES\nlocal dimension 3\npermutations [[[1, 2, 0]]]\n'
     'phase exponents (mod 3) [([0], 0), ([1], 1), ([2], 2)]\nsquared norm before normalization 3'),
    ('composite','--certificate 1 1 1 6 3 0',0,
     'YES\nlocal dimension 2\npermutations [[[1, 0]]]\n'
     'phase exponents (mod 6) [([0], 0), ([1], 3)]\nsquared norm before normalization 2'),
    ('cyclic-no','--certificate 1 2 1 4 2,0 0,0',0,'NO\nlength 2\nsigned clauses [(0, false), (1, true)]'),
    ('arity6','6 2 1 2 1,0 0,0 0,0 0,0 0,0 0,0 0,0',0,'NO'),
    ('bad-modulus','1 1 1 1 0 0',2,'invalid game shape, modulus, target or question')]:
    record=log/('cli-'+label+'.log')
    run(['lean','-j1','--run','tools/Cyclic.lean',*argv.split()],home,record,code)
    require(record.read_text().strip()==ans,'CLI '+label)
for label,argv,code,ans in [
    ('lat-in','1 2 1 1,-1 0,0',0,
     'YES\nshortest word length 2\nsigned clauses [(0, true), (1, false)]'),
    ('lat-out','1 1 1 -6 0',0,
     'NO\nleast separating modulus 4\ncharacter [1]\nresidue 2\nseparating game witness dimension 4'),
    ('lat-invalid','1 2 2 0 0,1',2,'expected m signed coordinates')]:
    record=log/('cli-'+label+'.log')
    run(['lean','-j1','--run','tools/Lattice.lean',*argv.split()],home,record,code)
    require(record.read_text().strip()==ans,'CLI '+label)
for label,argv,code,ans in [
    ('lift-any','3 2 2 2 +0,+1,-0,-1 0,1 0,1 0,1',0,
     'sufficient depth test failed\nYES\nshortest lift length 4\n+0,+1,-0,-1'),
    ('lift-no','3 2 2 3 +0,+1,-0,-1 0,1 0,1 0,1',0,'sufficient depth test failed\nNO'),
    ('lift-given','2 4 2 2 +0,+1,-0,-3,-0,+2 0,0,1,1 1,0,1,0',0,
     'sufficient depth test passed\nYES\nshortest lift length 6\n+0,+1,-0,-3,-1,+3'),
    ('lift-malformed','1 1 1 2 +1 0',2,'invalid shape, depth, letter or question')]:
    record=log/('cli-'+label+'.log')
    run(['lean','-j1','--run','tools/Lift.lean',*argv.split()],home,record,code)
    require(record.read_text().strip()==ans,'CLI '+label)
for label,argv,code,ans in [
    ('marked-lift','lift 2 3 3 2 +0,-2,+1,-0,+2,-1 1,2,0 1,1,2',0,
     'YES\nshortest lift length 4\n+0,+1,-0,-1'),
    ('marked-rel','relation 1 2 2 2 +1 1,0',0,'YES\nshortest relation length 1\n+1'),
    ('marked-neg','relation 1 2 2 2 +0 1,0',0,'NO'),
    ('marked-invalid','lift 1 1 1 2 +0 1',2,'invalid shape, depth, letter or question'),
    ('marked-depth','relation 1 2 1 3 +0 0,0',2,'the relation command requires depth 2')]:
    record=log/('cli-'+label+'.log')
    run(['lean','-j1','--run','tools/Marked.lean',*argv.split()],home,record,code)
    require(record.read_text().strip()==ans,'CLI '+label)
info('Command-line tests passed')
require(inputs==stamp(inputpaths),'inputs changed')
if args.checkers:
    info('Exporting and checking the full terms of',len(roots),'roots')
    cmd=[sys.executable,'-B','replay.py','joint','--mod',*mods,'--thm',*roots,
         '--log',str(log/'terms'),'--jobs',str(min(3,args.jobs))]
    if args.xz:cmd.append('--xz')
    run(cmd,home,log/'replay.log')
    # Strip only the temporary filename prefix, before stamping the reports.
    lines=(log/'replay.log').read_text().splitlines()
    for i,line in enumerate(lines):
        if line.startswith(('leanchecker leanchecker ','con-ron con-ron ','nanoda nanoda_bin ')):
            words=shlex.split(line)
            words[-1]=Path(words[-1]).name
            lines[i]=shlex.join(words)
    (log/'replay.log').write_text('\n'.join(lines)+'\n')
    require(standard.checked_text((log/'terms/joint-nanoda.log').read_text(), roots),
            'printed root or standard axiom type check failed')
    info('Type signatures of all three standard axioms checked against Nanoda output')
    info('Lean kernel, verified Con-Ron and Nanoda passed')
    if args.xz:
        run([sys.executable,'-B','tools/inspect_terms.py',str(log/'terms'),
             '--roots','tools/roots.txt'],home,log/'audit.log')
        ndecl=re.findall(r'^total declaration records (\d+)$',(log/'audit.log').read_text(),re.M)
        require(len(ndecl)==1 and
                standard.checked_count((log/'terms/joint-con-ron.log').read_text(),int(ndecl[0])),
                'Con-Ron declaration count or synthetic record mismatch')
        info('Structural audit of the archived proof terms passed')
require(inputs==stamp(inputpaths),'inputs changed after replay')
require(toolhashes==toolstamp(),'tools changed during build')
require(imported()==(importstamp,nimports),'compiled dependencies changed during tests or replay')
# Relative to logs/ here and verification/ in the distributed package.
records=[x for x in [*log.iterdir(),*(log/'terms').glob('*')] if x.is_file()]
reports=log/'reports.sha256'
reports.write_text(''.join(f'{sha(x)}  {x.relative_to(log)}\n' for x in sorted(records)))
info('Report manifest SHA-256',sha(reports))
info(f'Done in {time.monotonic()-started:.1f} s')
