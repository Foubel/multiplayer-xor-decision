"""Independent, version-specific check on the pretty-printed base axioms.
These are the statements printed by the recorded Nanoda release. Any
change in its pretty printer can require manual comparison of the output.
"""
import json
import re

AXIOMS = {
    'axiom propext {a b : Prop} : Iff a b → Eq a b',
    'axiom Quot.sound.{u} {α : Sort u} {r : α → α → Prop} {a b : α} : r a b → Eq (Quot.mk r a) (Quot.mk r b)',
    'axiom Classical.choice.{u} {α : Sort u} : Nonempty α → α',
}

def checked_text(log, roots):
    printed = [x.split('.{')[0] for x in re.findall(r'^theorem (\S+)',log,re.M)]
    axioms = [line.strip() for line in log.splitlines() if line.startswith('axiom ')]
    return (len(printed)==len(set(printed))==len(roots) and set(printed)==set(roots)
            and len(axioms)==len(set(axioms))==3 and set(axioms)==AXIOMS)

def decode_unique(text):
    def pairs(xs):
        if len(xs) != len(dict(xs)):
            raise ValueError('duplicate configuration key')
        return dict(xs)
    return json.loads(text, object_pairs_hook=pairs)

def exported_count(path, roots):
    """Count declarations using a separate structural pass over the export."""
    import subprocess
    import sys
    from pathlib import Path
    script = Path(__file__).with_name('inspect_terms.py')
    result = subprocess.run([sys.executable,'-B',str(script),str(path),'--roots',str(roots)],
                            check=True, stdout=subprocess.PIPE, text=True)
    counts = re.findall(r'^total declaration records (\d+)$',result.stdout,re.M)
    if len(counts) != 1:
        raise ValueError('missing declaration count')
    return int(counts[0])

def checked_count(log, n):
    counts = re.findall(r'accepted (\d+) declarations \(--verified\)',log)
    parsed = re.findall(r"(\d+) fold records .* the file's (\d+), (\d+) built-in prelude records synthesised",log)
    return counts == [str(n)] and parsed == [(str(n),str(n),'0')]

