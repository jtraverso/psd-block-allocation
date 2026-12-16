"""Port the shippable Paper IV 1.0.1 modules into the package as module-system files.

Only the header changes: copyright block, `module`, `public import` lines (renamed to the
package prefix / the registered dependency modules) and `@[expose] public section`.
Everything after the original import block is copied byte-identically (LF line endings).
Writes a JSON change record.
usage: python -X utf8 p4port.py SRC_LEAN_DIR PKG_DIR SUBSET_JSON RECORD_JSON
"""
import hashlib, json, os, re, sys

SRC, PKG, SUBSET, RECORD = sys.argv[1:5]
PREFIX = 'PSDBlockAllocation'
COPY = ('/-\nCopyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.\n'
        'Released under Apache 2.0 license as described in the file LICENSE.\n'
        'Authors: Juan Pablo Traverso Gianini\n-/\n')
good = json.load(open(SUBSET))['good']
GOOD = set(good)
RENAME = {'ChordalDirac': 'GraphClassesLib.Erdos81PaperIIContrib.Chordal'}
EXTERNAL = ('Mathlib', 'Lean', 'Batteries', 'Aesop', 'Qq', 'Init', 'Std', 'Poisson', 'MatchingPolytope', 'LeanPool', 'BaranyaiLib', 'GraphClassesLib')
IMP = re.compile(r'^import\s+(.+?)\s*$')


def map_import(m):
    if m in GOOD:
        return PREFIX + '.' + m
    if m in RENAME:
        return RENAME[m]
    if m.split('.')[0] in EXTERNAL:
        return m
    raise SystemExit(f'unmapped import {m}')


record = []
for m in good:
    src = os.path.join(SRC, *m.split('.')) + '.lean'
    raw = open(src, 'rb').read()
    text = raw.decode('utf-8').replace('\r\n', '\n')
    lines = text.split('\n')
    i = 0
    pre, imps = [], []
    while i < len(lines):
        s = lines[i]
        mm = IMP.match(s)
        if mm:
            for tok in mm.group(1).split():
                imps.append(tok)
            i += 1
        elif not imps and s.startswith('/-') and not s.startswith('/-!'):
            while True:
                pre.append(lines[i])
                i += 1
                if '-/' in lines[i - 1]:
                    break
        elif s.strip() == '' or s.strip().startswith('--'):
            if imps:
                # blank line inside/after import block: stop only at first non-import content
                j = i
                while j < len(lines) and lines[j].strip() == '':
                    j += 1
                if j < len(lines) and IMP.match(lines[j]):
                    i = j
                    continue
                break
            pre.append(s)
            i += 1
        else:
            break
    precomment = '\n'.join(pre).strip('\n')
    rest = '\n'.join(lines[i:]).lstrip('\n')
    new_imps = [map_import(x) for x in imps]
    if not new_imps:
        raise SystemExit(f'{m}: no imports')
    header = (COPY + (precomment + '\n' if precomment else '') + 'module\n\n'
              + ''.join(f'public import {x}\n' for x in new_imps) + '\n')
    # The expose section opens after the module docstring if the file starts with one.
    if rest.startswith('/-!'):
        k = rest.index('-/') + 2
        body = rest[:k] + '\n\n@[expose] public section\n' + rest[k:]
    else:
        body = '@[expose] public section\n\n' + rest
    out = header + body
    dst = os.path.join(PKG, PREFIX, *m.split('.')) + '.lean'
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    open(dst, 'w', encoding='utf-8', newline='\n').write(out)
    record.append({'module': PREFIX + '.' + m, 'source_module': m,
                   'source_sha256_lf': hashlib.sha256(text.encode()).hexdigest(),
                   'body_sha256_lf': hashlib.sha256(rest.encode()).hexdigest(),
                   'imports_old': imps, 'imports_new': new_imps})
json.dump(record, open(RECORD, 'w'), indent=1)
print(len(record), 'files ported')
