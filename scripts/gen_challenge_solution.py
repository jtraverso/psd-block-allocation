"""Generate PSDBlockAllocationChallenge.lean (= PSDBlockAllocationSpec.lean definitions + the
sorried statements of scripts/challenge_theorems.lean.txt) and PSDBlockAllocationSolution.lean
(imports the Spec and the library; bridges of scripts/solution_body.lean.txt; the same statements
with the proofs of scripts/solution_proofs.lean.txt), and comparator.json's theorem list.
usage: python -I -X utf8 scripts/gen_challenge_solution.py PACKAGE_ROOT"""
import json, os, re, sys

root = sys.argv[1]
rd = lambda p: open(os.path.join(root, p), encoding='utf-8').read()
wr = lambda p, s: open(os.path.join(root, p), 'w', encoding='utf-8', newline='\n').write(s)
spec = rd('PSDBlockAllocationSpec.lean')
thms = rd('scripts/challenge_theorems.lean.txt')
body = rd('scripts/solution_body.lean.txt')
proofs_txt = rd('scripts/solution_proofs.lean.txt')

head_end = spec.index('/-!')
doc_end = spec.index('-/', head_end) + 2
header = spec[:spec.index('module')]
spec_doc = spec[head_end:doc_end]
ch_doc = spec_doc.replace(
    '# Block allocation for sparse semidefinite images: definitions',
    '# Block allocation for sparse semidefinite images: Challenge').replace(
    'The definitions used by the statements of `PSDBlockAllocationChallenge`',
    'The definitions and statements formalized from Paper IV').replace(
    'This file is the Challenge without its theorems; the Solution\nimports it, so the Challenge and the Solution share the same constants.',
    'The definitions are those of\n`PSDBlockAllocationSpec` (verbatim); the statements are proved in `PSDBlockAllocationSolution`.')
assert ch_doc != spec_doc
wr('PSDBlockAllocationChallenge.lean', spec[:head_end] + ch_doc + spec[doc_end:] + thms)

names = re.findall(r'^theorem (\S+)', thms, flags=re.M)
proofs = {}
for blk in proofs_txt.split('@@ ')[1:]:
    name, _, pf = blk.partition('\n')
    proofs[name.strip()] = pf.rstrip('\n')
assert sorted(proofs) == sorted(names), (set(proofs) ^ set(names))
sol_thms = thms
for n in names:
    pat = re.compile(r'(^theorem ' + re.escape(n) + r'\b.*?:= by\n)  sorry\n', re.S | re.M)
    sol_thms, k = pat.subn(lambda m: m.group(1) + proofs[n] + '\n', sol_thms, count=1)
    assert k == 1, n
assert 'sorry' not in sol_thms

need = ['AllocationPrinciple', 'GraphAllocation', 'UnifiedPSD.GramSplit', 'UnifiedPSD.PoissonRankTwo',
        'UnifiedPSD.C4Gram', 'UnifiedPSD.BookPoisson', 'UnifiedPSD.GemAlgebra', 'GemPolynomial',
        'GemPositiveRoot', 'HouseScalar', 'HouseCertificate', 'RetentionCertificates']
for m in need:
    assert os.path.exists(os.path.join(root, 'PSDBlockAllocation', *m.split('.')) + '.lean'), m
sol = header + 'module\n\npublic import PSDBlockAllocationSpec\n' + ''.join(
    f'public import PSDBlockAllocation.{m}\n' for m in need) + '''
/-!
# Block allocation for sparse semidefinite images: Solution

Proofs of the statements of `PSDBlockAllocationChallenge`. The definitions come from
`PSDBlockAllocationSpec` (identical to those of the Challenge); the proofs are thin wrappers over
the library `PSDBlockAllocation` (namespace `UnifiedPSD`), whose definitions have the same bodies
(bridged by unfolding, by case splits for the definitions by pattern matching, by the membership
characterization `gluedState_mem_iff`, and by the equivalence between `HasPoissonLaw` and
`Nonempty` of the structure `UnifiedPSD.PoissonRankTwo.FinitePoissonLaw`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

set_option linter.unusedSectionVars false
''' + body + sol_thms
wr('PSDBlockAllocationSolution.lean', sol)

cmp = json.loads(rd('comparator.json')) if os.path.exists(os.path.join(root, 'comparator.json')) else {}
cmp['challenge_module'] = 'PSDBlockAllocationChallenge'
cmp['solution_module'] = 'PSDBlockAllocationSolution'
cmp['theorem_names'] = ['BlockAllocation.' + n for n in names]
defs = re.findall(r'^(?:def|abbrev) (\S+)', spec, flags=re.M)
cmp['definition_names'] = ['BlockAllocation.' + d for d in defs]
cmp['permitted_axioms'] = ['propext', 'Quot.sound', 'Classical.choice']
cmp['enable_nanoda'] = True
order = ['challenge_module', 'solution_module', 'theorem_names', 'definition_names',
         'permitted_axioms', 'enable_nanoda']
wr('comparator.json', json.dumps({k: cmp[k] for k in order}, indent=2, ensure_ascii=False) + '\n')
ax = 'import PSDBlockAllocationSolution\n\n' + ''.join(
    f'#print axioms BlockAllocation.{n}\n' for n in names)
wr('scripts/Axioms.lean.txt', ax)
print(len(names), 'theorems,', len(defs), 'definitions')
