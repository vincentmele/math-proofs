#!/usr/bin/env python3
"""Stage 3: derives, in a scratch folder, the modules of stages 1 to 2b and of `PWStable.lean` and `PWBases.lean` that the stage-3 proof file
imports.  Several of them repeat copies of the same definitions, and of some same-named lemmas, so that no two of the original
files can be imported together.  Every derived file is the original with (1) the definitions that an earlier module of the
chain already declares removed (after checking that the removed text is byte for byte the text of that module), (2) an
`import` line added, and, for PWStable only, (3) the namespace of the proof block renamed from `PW` to `PWS`, with the
statement definitions brought in by `open PW (...)`.  No proof line is otherwise changed.

Usage:  derive-3.py <repo lean/new dir> <scratch dir>
Writes <scratch>/{PWExistStatement,PWExist2bProp74,PWExist2b78,PWExist2a,PWBases,PWStable}.lean (+ copies of the helpers).
"""
import re, sys, os, shutil

new = sys.argv[1]
out = sys.argv[2]
e272 = os.path.join(new, 'exist')
e270 = new
e271 = new

def read(p):
    with open(p, encoding='utf-8') as f:
        return f.read().split('\n')

def write(p, lines):
    with open(p, 'w', encoding='utf-8') as f:
        f.write('\n'.join(lines))

def find_def(lines, name):
    """(start, end) of the block of `def name` including its docstring; end exclusive.  The block body (from the def line) ends at a blank line."""
    pat = re.compile(r'^(noncomputable )?def ' + re.escape(name) + r'\b')
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    assert len(idx) == 1, (name, idx)
    i = idx[0]
    s = i
    if i > 0 and lines[i - 1].rstrip().endswith('-/'):
        j = i - 1
        while not lines[j].lstrip().startswith('/--'):
            j -= 1
        s = j
    e = i
    while e < len(lines) and lines[e].strip() != '':
        e += 1
    return s, e, i

def body(lines, name):
    s, e, i = find_def(lines, name)
    return lines[i:e]

def strip_defs(lines, names, base_lines):
    for n in names:
        assert body(lines, n) == body(base_lines, n), ('definition differs from the base module: ' + n)
        s, e, i = find_def(lines, n)
        # remove the block and one following blank line
        end = e + 1 if e < len(lines) and lines[e].strip() == '' else e
        lines = lines[:s] + lines[end:]
    return lines

def add_import_after_last_import(lines, imp):
    last = max(i for i, l in enumerate(lines) if l.startswith('import '))
    return lines[:last + 1] + [imp] + lines[last + 1:]

def drop_print(l):
    l = [x for x in l if not x.startswith('#print axioms')]
    while l and l[-1].strip() in ('', 'open PW in'):
        l.pop()
    return l + ['']

os.makedirs(out, exist_ok=True)

# helpers without statement: copied unchanged
for h in ['PWExist2bModuli', 'PWExist2bChain', 'PWExist2bOdd', 'PWExist2b78Aux', 'PWExist2b78Main', 'PWExistStatement']:
    shutil.copy(os.path.join(e272, h + '.lean'), os.path.join(out, h + '.lean'))

base = read(os.path.join(e272, 'PWExistStatement.lean'))

# 2bProp74: eM, Seeds74, Prop74 are declared by PWExistStatement
l = read(os.path.join(e272, 'PWExist2bProp74.lean'))
l = strip_defs(l, ['eM', 'Seeds74', 'Prop74'], base)
l = add_import_after_last_import(l, 'import PWExistStatement')
write(os.path.join(out, 'PWExist2bProp74.lean'), l)

# 2b78: carmichaelLambda is declared by PWExistStatement
l = read(os.path.join(e272, 'PWExist2b78.lean'))
l = strip_defs(l, ['carmichaelLambda'], base)
l = add_import_after_last_import(l, 'import PWExistStatement')
write(os.path.join(out, 'PWExist2b78.lean'), l)

# 2a: the stage-1 proof modules are replaced by the statement module; the headline block at the end (which instantiates
# the hypotheses by the stage-1 theorems) is cut; the conditional theorems `theorem17Covered_of` etc. stay.
l = read(os.path.join(e272, 'PWExist2a.lean'))
assert l[2] == 'import PWExistOdd' and l[3] == 'import PWExistR1', l[:5]
l = l[:2] + ['import PWExistStatement'] + l[4:]
k = [i for i, x in enumerate(l) if x.startswith('/-! ## The headline theorems (stage 2a)')]
assert len(k) == 1
l = l[:k[0]]
write(os.path.join(out, 'PWExist2a.lean'), l)

# PWBases: IsPseudoprime is declared by PWExistStatement
l = read(os.path.join(e271, 'PWBases.lean'))
l = strip_defs(l, ['IsPseudoprime'], base)
l = add_import_after_last_import(l, 'import PWExistStatement')
l = drop_print(l)
bases = l
write(os.path.join(out, 'PWBases.lean'), l)

# PWStable: the seven definitions shared with PWBases are removed; the proof block is moved to namespace PWS
l = read(os.path.join(e270, 'PWStable.lean'))
l = strip_defs(l, ['coprimePart', 'ell', 'CondH', 'CondG', 'CondJacobi', 'PWConditions', 'CondIIIstar'],
               read(os.path.join(e271, 'PWBases.lean')))
l = add_import_after_last_import(l, 'import PWBases')
# the proof block starts at the second `namespace PW`
ns = [i for i, x in enumerate(l) if x == 'namespace PW']
assert len(ns) == 2, ns
l[ns[1]] = 'namespace PWS\n\nopen PW (coprimePart ell CondH CondG CondJacobi PWConditions CondIIIstar LiftPW StablePW M0 Target TheoremA TheoremAOdd)'
l = drop_print(l)
# the last `end PW` closes the proof block
ends = [i for i, x in enumerate(l) if x == 'end PW']
assert len(ends) == 2, ends
l[ends[1]] = 'end PWS'
write(os.path.join(out, 'PWStable.lean'), l)
print('derived modules written to', out)
