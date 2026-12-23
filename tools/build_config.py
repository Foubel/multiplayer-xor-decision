"""Generate the Lean module membership and the theorem check file."""
import json
from pathlib import Path
src=Path('src')
modules = sorted(p.stem for p in src.glob('*.lean'))
base='''name = "xorGeneral"
version = "1.0.0"
defaultTargets = ["XorGeneral"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"

[[lean_lib]]
name = "XorGeneral"
srcDir = "src"
roots = [
'''
Path('lakefile.toml').write_text(base+',\n'.join('  '+json.dumps(m) for m in modules)+'\n]\n')
f=Path('lake-manifest.json')
obj=json.loads(f.read_text())
obj['name']='xorGeneral'
f.write_text(json.dumps(obj,indent=1)+'\n')
roots=Path('tools/roots.txt').read_text().split()
header=Path('tools/imports.txt').read_text().split()
Path('tests/Checks.lean').write_text(''.join(f'import {m}\n' for m in header)+'\n'+
    ''.join(f'#print axioms {n}\n' for n in roots))
