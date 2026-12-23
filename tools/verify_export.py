#!/usr/bin/env python3
"""Replay an archived, transitive Lean export offline without Mathlib.
Uses leanchecker, con-ron --verified and nanoda_bin, as found on PATH.
Never invokes a command from a file in the verification directory.
"""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time
import standard

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--terms', type=Path, default=root / 'verification' / 'terms')
parser.add_argument('--roots', type=Path, default=root / 'tools' / 'roots.txt')
parser.add_argument('--jobs', type=int, default=2)
parser.add_argument('--save', type=Path, help='fresh directory for recheck logs')
a = parser.parse_args()
if a.jobs < 1:
    parser.error('positive job count required')
if a.save:
    a.save.mkdir(parents=True, exist_ok=False)
names = a.roots.read_text().split()
def require(cond, message):
    if not cond:
        raise SystemExit(message)
require(names and len(set(names)) == len(names), 'empty or duplicate roots')
config = standard.decode_unique((a.terms / 'joint-nanoda.json').read_text())
expected = dict(export_file_path='joint.ndjson', permitted_axioms=['propext', 'Classical.choice', 'Quot.sound'],
                       unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                       pp_declars=names, pp_to_stdout=True)
require(json.dumps(config,sort_keys=True)==json.dumps(expected,sort_keys=True), 'unexpected verifier configuration')
programs = ['leanchecker', 'con-ron', 'nanoda_bin']
for cmd in programs:
    require(shutil.which(cmd), 'missing executable: ' + cmd)
def run(work, cmd, success):
    log = (a.save or work) / (cmd[0]+'.log')
    print('Running',cmd[0],flush=True)
    t = time.monotonic()
    with log.open('wb') as f:
        proc = subprocess.run(cmd, cwd=work, stdout=f, stderr=subprocess.STDOUT,
                              env={**os.environ,'LEAN_NUM_THREADS':str(a.jobs)})
    text = log.read_text()
    require(proc.returncode==0 and success(text), f'{cmd[0]} failed: {text[-1200:]}')
    print(cmd[0], 'accepted in',round(time.monotonic()-t,1),'s',flush=True)
def nanoda_ok(log):
    return standard.checked_text(log,names)
count = standard.exported_count(a.terms, a.roots)
print('Verified structure for',count,'declaration records',flush=True)
with tempfile.TemporaryDirectory(prefix='xor-replay-') as td:
    work = Path(td)
    target = work / 'joint.ndjson'
    h = hashlib.sha256()
    with lzma.open(a.terms / 'joint.ndjson.xz', 'rb') as f, target.open('wb') as out:
        while chunk := f.read(1 << 20):
            h.update(chunk)
            out.write(chunk)
    require((a.terms/'joint.sha256').read_text().split() == [h.hexdigest(),'joint.ndjson'],
            'wrong uncompressed digest')
    print('SHA256',h.hexdigest(),flush=True)
    print('Named theorem roots',len(names),flush=True)
    (work / 'nanoda.json').write_text(json.dumps(config))
    run(work, ['leanchecker','--from-export','joint.ndjson'],
        lambda s:'Lean default kernel accepts the solution' in s)
    run(work, ['con-ron','--verified',f'--jobs={a.jobs}','--progress=10000','joint.ndjson'],
        lambda s:standard.checked_count(s,count))
    run(work, ['nanoda_bin','nanoda.json'],nanoda_ok)
    with target.open('rb') as f:
        require(hashlib.file_digest(f,'sha256').digest()==h.digest(),'term file changed during checks')
    print('Agreement on the complete export.')

