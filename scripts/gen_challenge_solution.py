"""Generate PSDBlockAllocationChallenge.lean and PSDBlockAllocationSolution.lean.

The Challenge is PSDBlockAllocationSpec.lean (definitions, verbatim) followed by the statements
of scripts/statements.lean.txt with `sorry`.  The Solution imports the Spec and the library and
repeats the same statements, each `sorry` replaced by the proof of
scripts/solution_proofs.lean.txt.  usage: python -X utf8 scripts/gen_challenge_solution.py
"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rd = lambda p: open(os.path.join(ROOT, p), encoding='utf-8').read()

spec = rd('PSDBlockAllocationSpec.lean')
stmts = rd('scripts/statements.lean.txt')
proofs = rd('scripts/solution_proofs.lean.txt')

LIB = ['UnifiedPSD.PoissonRankTwo', 'GraphPairCapacity', 'GraphRetention', 'GraphPoweredRetention',
       'GraphFullThreshold', 'FiniteBlockDecomposition', 'GraphCliqueBlocks',
       'GraphChordalRationality', 'BookStructure', 'GeneralPairCapacity', 'C4Curve',
       'GraphPoissonAllocation', 'GraphPoissonTopology', 'GraphPoissonThinning',
       'GraphBlockExtraction', 'GraphRationalityInduced', 'GraphLocalityTheorems',
       'GraphBlockLocality', 'GraphC4Nonconvex', 'DiagonalCouplingMaximum', 'GraphHouse',
       'TableOneConsequences', 'GraphBookRetention', 'GraphC4', 'C4PoweredCurve',
       'C4ThresholdEnclosure', 'GraphPentagon', 'GraphK2m', 'RankTwoBlockRetention',
       'PoissonChernoff', 'GraphThresholdLocality', 'LocalMinimumRetention', 'GraphOddClique',
       'GraphSmallCliques', 'GraphCliqueArithmetic', 'GraphSubquadraticObstruction',
       'GraphGemRationality', 'GemPositiveRoot', 'AlgorithmStatements',
       'BookFormulaStatement', 'CompactLawStatement', 'GraphBlockEdgePartition']

COPY = ('/-\nCopyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.\n'
        'Released under Apache 2.0 license as described in the file LICENSE.\n'
        'Authors: Juan Pablo Traverso Gianini\n-/\n')

# --- proofs ---------------------------------------------------------------------------------
blocks = re.split(r'^-- @(header|proof \S+)\n', proofs, flags=re.M)
header = ''
proof = {}
for i in range(1, len(blocks), 2):
    tag, body = blocks[i], blocks[i + 1].rstrip('\n') + '\n'
    if tag == 'header':
        header = body
    else:
        proof[tag.split()[1]] = body

# --- statements -----------------------------------------------------------------------------
parts = re.split(r'^-- @thm (\S+)\n', stmts, flags=re.M)
names = parts[1::2]
assert set(names) == set(proof), (set(names) ^ set(proof))
ch_stmts = parts[0]
so_stmts = parts[0]
for name, body in zip(parts[1::2], parts[2::2]):
    assert body.count('  sorry\n') == 1, name
    ch_stmts += body
    so_stmts += body.replace('  sorry\n', proof[name])

# --- Challenge ------------------------------------------------------------------------------
end = '\nend BlockAllocation\n'
old = """This file holds the definitions used by the statements of `PSDBlockAllocationChallenge`, which
repeats them verbatim; the Solution imports this file."""
new = """The definitions are those of `PSDBlockAllocationSpec` (verbatim); the statements below are
proved in `PSDBlockAllocationSolution`."""
assert spec.count(old) == 1 and spec.endswith(end)
challenge = spec.replace(old, new).replace(': definitions', ': Challenge', 1)
challenge = challenge[:-len(end)] + '\n' + ch_stmts.rstrip('\n') + '\n' + end
open(os.path.join(ROOT, 'PSDBlockAllocationChallenge.lean'), 'w', encoding='utf-8',
     newline='\n').write(challenge)

# --- Solution -------------------------------------------------------------------------------
imports = 'public import PSDBlockAllocationSpec\n' + ''.join(
    f'public import PSDBlockAllocation.{m}\n' for m in LIB)
solution = (COPY + 'module\n\n' + imports + '''
/-!
# Block allocation for sparse semidefinite images: Solution

Proofs of the statements of `PSDBlockAllocationChallenge`. The definitions come from
`PSDBlockAllocationSpec` (identical to those of the Challenge); the proofs are thin wrappers over
the library `PSDBlockAllocation` (namespace `UnifiedPSD`), the Lean source of the Paper IV
release 1.0.1 ported to the module system, whose definitions have the same bodies (bridged in
`BlockAllocation.Bridge`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace BlockAllocation

''' + header + '\n' + so_stmts.rstrip('\n') + '\n' + end)
open(os.path.join(ROOT, 'PSDBlockAllocationSolution.lean'), 'w', encoding='utf-8',
     newline='\n').write(solution)
print(len(names), 'statements')

# --- comparator.json and the axiom script ---------------------------------------------------
import json
defs = re.findall(r'^(?:def|abbrev|structure)\s+(?:\{[^}]*\}\s*)?([A-Za-z_][\w]*)', spec, re.M)
comp = {
    'challenge_module': 'PSDBlockAllocationChallenge',
    'solution_module': 'PSDBlockAllocationSolution',
    'theorem_names': [f'BlockAllocation.{n}' for n in names],
    'definition_names': [f'BlockAllocation.{d}' for d in defs],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}
open(os.path.join(ROOT, 'comparator.json'), 'w', encoding='utf-8', newline='\n').write(
    json.dumps(comp, indent=2, ensure_ascii=False) + '\n')
open(os.path.join(ROOT, 'checks', 'Axioms.lean.txt'), 'w', encoding='utf-8', newline='\n').write(
    'import PSDBlockAllocationSolution\n\n' + ''.join(
        f'#print axioms BlockAllocation.{n}\n' for n in names))
print(len(defs), 'definitions:', ' '.join(defs))
