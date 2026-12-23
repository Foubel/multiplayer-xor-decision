#!/usr/bin/env python3
"""Check an exported closure against the independently selected Lean theorem list.
This structural check neither type-checks terms nor establishes equivalence
with a different build. Use verify_export.py for the three kernel replays.
"""
import argparse
from collections import Counter
import hashlib
import json
import lzma
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('terms', nargs='?', type=Path, default=root/'verification/terms')
parser.add_argument('--roots', type=Path, default=root/'tools/roots.txt')
args = parser.parse_args()
terms = args.terms
permitted = ['propext', 'Classical.choice', 'Quot.sound']
requested = args.roots.read_text().split()
expected = set(requested)
if not expected or len(requested) != len(expected):
    raise ValueError('empty or duplicate theorem roots')

def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError('duplicate JSON key')
    return obj

decoder = json.JSONDecoder(object_pairs_hook=unique)
config = decoder.decode((terms/'joint-nanoda.json').read_text())
required = dict(export_file_path='joint.ndjson', permitted_axioms=permitted,
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                pp_declars=requested, pp_to_stdout=True)
if json.dumps(config, sort_keys=True) != json.dumps(required, sort_keys=True):
    raise ValueError('Nanoda configuration or ordered theorem list differs from the requested roots')

names = {0: ''}
kinds = Counter()
roots = set()
axioms = set()
theorems = set()
h = hashlib.sha256()
exprs = {'app', 'bvar', 'const', 'forallE', 'lam', 'letE', 'proj', 'sort', 'natVal', 'strVal'}
levels = {'param', 'max', 'imax', 'succ'}
forbidden = {'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat'}

def check_decl(d):
    if d.get('isUnsafe', False) is not False or d.get('safety', 'safe') != 'safe':
        raise ValueError('unsafe or partial declaration')
    name = names[d['name']]
    if name in forbidden:
        raise ValueError(name)
    return name

with lzma.open(terms/'joint.ndjson.xz', 'rb') as f:
    for line, raw in enumerate(f, 1):
        h.update(raw)
        item = decoder.decode(raw.decode('utf-8'))
        if line == 1:
            if set(item) != {'meta'}:
                raise ValueError('missing export header')
            print('format', item['meta'])
        elif len(item) == 2 and 'ie' in item and exprs.intersection(item):
            continue
        elif len(item) == 2 and 'il' in item and levels.intersection(item):
            continue
        elif len(item) == 2 and 'in' in item and ('str' in item or 'num' in item):
            index = item['in']
            if index in names:
                raise ValueError(f'duplicate name index on line {line}')
            data = item.get('str', item.get('num'))
            parent = names[data['pre']]
            # Numeric parts and literal dots are distinct from dotted string components.
            part = data['str'] if 'str' in item else '#' + str(data['i'])
            if '.' in part or not part:
                part = '«' + part + '»'
            names[index] = parent + '.' + part if parent else part
        elif len(item) == 1 and 'inductive' in item:
            block = item['inductive']
            for cat in ['types', 'ctors', 'recs']:
                for d in block[cat]:
                    check_decl(d)
            kinds['inductive blocks'] += 1
        elif len(item) == 1 and {'thm', 'def', 'axiom', 'quot', 'opaque'}.intersection(item):
            kind, d = next(iter(item.items()))
            name = check_decl(d)
            kinds[kind] += 1
            if kind == 'axiom':
                axioms.add(name)
            if kind == 'thm':
                if name in expected:
                    if name in roots:
                        raise ValueError('duplicate theorem root ' + name)
                    roots.add(name)
                if name.startswith('XG.'):
                    theorems.add(name)
        else:
            raise ValueError(f'unrecognized export record on line {line}')

digest = h.hexdigest()
if (terms/'joint.sha256').read_text().split() != [digest, 'joint.ndjson']:
    raise ValueError('wrong uncompressed digest or filename')
if axioms.difference(permitted):
    raise ValueError(axioms)
if roots != expected:
    raise ValueError('missing theorem roots: ' + str(sorted(expected - roots)))
print('sha256', digest)
print('all exported axioms', sorted(axioms))
print('declaration records', dict(kinds))
print('total declaration records', sum(kinds.values()))
print('XG theorem records', len(theorems))
print('all named theorem roots present', len(roots))
print('no unsafe, partial or prohibited reduction declaration detected')
