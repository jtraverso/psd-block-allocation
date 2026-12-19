"""Port the Paper IV 1.0.1 modules into the package as module-system files.

Only the header changes: copyright block, `module`, `public import` lines (renamed to the
package prefix / the required dependency modules) and `@[expose] public section`.
Everything after the original import block is copied byte-identically (LF line endings).
Exception: the modules of TRIM lose the declarations that use LeanPool.BeyondBethe (Nima Anari's
Beyond Bethe and Samuel Schlesinger's complexitylib); see DEDUP_REPORT.md.
Writes a JSON change record.
SUBSET_JSON: {"good": modules to write, "known": other local modules that an import may name}.
usage: python -X utf8 port_module_system.py SRC_LEAN_DIR PKG_DIR SUBSET_JSON RECORD_JSON
"""
import hashlib, json, os, re, sys

SRC, PKG, SUBSET, RECORD = sys.argv[1:5]
PREFIX = 'PSDBlockAllocation'
COPY = ('/-\nCopyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.\n'
        'Released under Apache 2.0 license as described in the file LICENSE.\n'
        'Authors: Juan Pablo Traverso Gianini\n-/\n')
UPSTREAM = 'https://github.com/openai/math, commit d8a83e95f2784780115951f4e26343f0de305676'
# Modules that repeat declarations of openai/math (OpenAI) with another namespace and imports: they
# keep the upstream attribution and do not get the author's copyright header.
THIRD_PARTY = {
    'BinaryRecursiveEval': 'lean/OAI/Computability/MatchingCount/RecursiveEval.lean',
    'BinaryRecursiveInvariant': 'lean/OAI/Computability/MatchingCount/RecursiveBounds.lean',
}
# Modules with declarations or proofs adapted from openai/math.
ADAPTED = {
    'OracleEllipsoid': 'State, IterationBlocks and InitialState in\n'
                       'lean/OAI/Combinatorics/KMedianRecovery/Recovery',
    'OracleEllipsoidHeight': 'Grid and VectorHeight in\n'
                             'lean/OAI/Combinatorics/KMedianRecovery/Recovery',
    'BinaryOddMincut': 'lean/OAI/Computability/MatchingCount/OddMincut.lean',
    'BinaryTerminalMincut': 'lean/OAI/Computability/MatchingCount/TerminalMincut.lean',
    'PairMatrixBridge': 'lean/OAI/Combinatorics/PerfectMatching/CompletePairs.lean',
}


def copyright_block(m):
    if m in THIRD_PARTY:
        return (f'/-\nFrom openai/math ({UPSTREAM}),\nfile {THIRD_PARTY[m]}.\n'
                'Upstream authors: OpenAI.\n'
                'Released under Apache 2.0 license as described in the file LICENSE.\n\n'
                'MODIFIED FILE: other imports and namespace, Lean module-system header; only the\n'
                'declarations used here.\n-/\n')
    if m in ADAPTED:
        return (f'/-\nContains declarations and proofs adapted from openai/math\n({UPSTREAM}):\n'
                f'{ADAPTED[m]}.\nUpstream authors: OpenAI. Released under Apache 2.0 license as '
                'described in the file LICENSE.\n\n'
                'Modifications: Copyright (c) 2026 Juan Pablo Traverso Gianini, released under the '
                'same license.\n-/\n')
    return COPY


subset = json.load(open(SUBSET))
good = subset['good']
GOOD = set(good) | set(subset.get('known', []))
RENAME = {'ChordalDirac': 'GraphClassesLib.Erdos81PaperIIContrib.Chordal'}
EXTERNAL = ('Mathlib', 'Lean', 'Batteries', 'Aesop', 'Qq', 'Init', 'Std', 'Poisson',
            'MatchingPolytope', 'LeanPool', 'BaranyaiLib', 'GraphClassesLib', 'OAI')
IMP = re.compile(r'^import\s+(.+?)\s*$')

# module -> (imports of the trimmed file,
#            [(start of the first deleted line, start of the line where the text resumes)],
#            [(old text, new text)])
TRIM = {
    'RationalExpressionMachine': (
        ['Mathlib.Data.Rat.Cast.Order'],
        [('def rawEval ', 'end UnifiedPSD.RationalExpressionMachine')],
        [('''/-! # Fixed rational programs compiled to verified polynomial-time bit machines

The cost assertion is `Complexity.FP`: a deterministic multitape Turing
machine with a proved polynomial bound in the input bitstring length.
It follows from the imported arithmetic machines and concrete composition
theorems, rather than a cost assigned to rational operations by definition.
-/''', '''/-! # Fixed rational expressions

Trimmed for the Palomar package: the release also compiles these expressions to the machine
model of complexitylib, through the Beyond Bethe library. Only the expressions and their value
are kept; `BinaryRationalExpressions` compiles them to the stack machines used here.
-/'''),
         ('open BeyondBethe Complexity\n\n', '')]),
    'RationalOracleMachine': (
        ['RationalExpressionMachine', 'PairRationalOracle'],
        [('def triangleProgram ', 'def pairExpressions '),
         ('def pairProgram ', 'end UnifiedPSD.RationalOracleMachine')],
        [('''/-! # Binary polynomial-time machines for the triangle and coordinate-pair oracles

The machines compute the actual six rational coordinates/value fields used
by the verified geometric pair optimizer. Their time bound is in the standard
bitstring Turing-machine class FP, not a unit-cost rational model.
-/''', '''/-! # Rational expressions for the triangle and coordinate-pair oracles

The expressions compute the actual six rational coordinates/value fields used by the verified
geometric pair optimizer. Trimmed for the Palomar package: the programs `triangleProgram` and
`pairProgram` of the release, in the machine model of complexitylib, are omitted.
-/'''),
         ('open BeyondBethe Complexity RationalExpressionMachine',
          'open RationalExpressionMachine')]),
    'BookPairGraphMachine': (
        ['BookRationalOracle', 'Mathlib.Data.List.OfFn', 'Mathlib.Logic.Equiv.Fin.Basic'],
        [('variable {ι : Type*} [Fintype ι] [DecidableEq ι]', '/-- Explicit ordering: the two hub'),
         ('def bookCoefficients ', 'end')],
        [('''/-! # The binary book oracle returns a raw supported-PSD optimizer

A fixed coordinate encoding transfers the output of the verified pair scan
to the actual book matrix domain. Only the numerical squared-edge vector
is returned; the real matrix is its proved feasible realization.
-/''', '''/-! # Coordinates of the book: reindexing lemmas and the order hubs, leaves

Trimmed for the Palomar package: the graph form of the book machine in the model of
complexitylib (`bookProgram_graph_polytime`) is omitted; `BinaryBookPadded` has the book
optimizer in the machine model used here.
-/'''),
         ('''open BeyondBethe Complexity BookPairBinaryMachine BookPairSelectionCorrectness
  BookPairGlobalMachine BookGraphCoordinates''', 'open BookGraphCoordinates')]),
    'MaterializedScalingFlow': (
        ['MaterializedResidualSearch'],
        [('/-- On the input pair `(capacity, signed flow)`', 'def augment ')],
        [('''number of residual comparisons. Every comparison is implemented by the
verified polynomial-time signed-rational comparison machine below.

The composed search/flow is not yet asserted to belong to FP: its complete
binary serialization and bounded-loop machine realization remain separate.
-/''', '''number of residual comparisons.

Trimmed for the Palomar package: the comparison machine `residualFlag` of the release, in the
machine model of complexitylib, is omitted.
-/'''),
         ('open OAI.BinaryMatching BeyondBethe Complexity\n', 'open OAI.BinaryMatching\n')]),
}


# Changes forced by the Lean module system: module -> [(old, new)].
EDITS = {
    # A private declaration cannot occur in the exposed body of a public definition.
    'BinaryPathFlow': [('private noncomputable def equal_computes',
                        'noncomputable def equal_computes')],
}


def trim(m, rest):
    imps, cuts, subs = TRIM[m]
    lines = rest.split('\n')
    for a, b in cuts:
        i = [k for k, l in enumerate(lines) if l.startswith(a)]
        assert len(i) == 1, (m, a, i)
        j = [k for k, l in enumerate(lines) if k > i[0] and l.startswith(b)]
        assert j, (m, b)
        lines[i[0]:j[0]] = []
    rest = '\n'.join(lines)
    for old, new in subs:
        assert rest.count(old) == 1, (m, old[:60])
        rest = rest.replace(old, new)
    assert 'BeyondBethe' not in rest and 'Complexity' not in rest, m
    return imps, rest


def map_import(m):
    if m in GOOD:
        return PREFIX + '.' + m
    if m in RENAME:
        return RENAME[m]
    if m.split('.')[0] in EXTERNAL and not m.startswith('LeanPool.BeyondBethe'):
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
    original = rest = '\n'.join(lines[i:]).lstrip('\n')
    used = imps
    if m in TRIM:
        used, rest = trim(m, rest)
    for old, new in EDITS.get(m, []):
        assert rest.count(old) == 1, (m, old)
        rest = rest.replace(old, new)
    new_imps = [map_import(x) for x in used]
    if not new_imps:
        raise SystemExit(f'{m}: no imports')
    header = (copyright_block(m) + (precomment + '\n' if precomment else '') + 'module\n\n'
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
    old_out = open(dst, encoding='utf-8').read() if os.path.isfile(dst) else None
    if old_out != out:  # keep the modification time of unchanged files
        open(dst, 'w', encoding='utf-8', newline='\n').write(out)
    record.append({'module': PREFIX + '.' + m, 'source_module': m,
                   'source_sha256_lf': hashlib.sha256(text.encode()).hexdigest(),
                   'body_sha256_lf': hashlib.sha256(original.encode()).hexdigest(),
                   'shipped_sha256_lf': hashlib.sha256(out.encode()).hexdigest(),
                   'body_identical': rest == original,
                   'imports_old': imps, 'imports_new': new_imps})
json.dump(record, open(RECORD, 'w', newline='\n'), indent=1)
print(len(record), 'files ported')
