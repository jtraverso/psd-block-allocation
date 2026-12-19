"""Write formalization.yaml (the alignment list follows scripts/statements.lean.txt).
usage: python -X utf8 scripts/gen_yaml.py"""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
stmts = open(os.path.join(ROOT, 'scripts', 'statements.lean.txt'), encoding='utf-8').read()
names = re.findall(r'^-- @thm (\S+)$', stmts, re.M)

SOURCE = {
    'poissonAdmissible_allocate': 'Theorem 2.2 (graph form, with the allocation budgets)',
    'isCompact_poissonAdmissible': 'Lemma 2.5 (compactness)',
    'poissonAdmissible_downward': 'Lemma 2.5 (thinning, 0 <= y <= z)',
    'retentionFactors_eq_Icc': 'Lemma 2.5 (retention factors form [0, kappa_r(G)])',
    'exists_block_psd_decomposition': 'Lemma 2.6 (block PSD decomposition)',
    'universallyRational_iff_induced_blocks': 'Proposition 2.7',
    'heterogeneous_retention_iff': 'Theorem 2.8',
    'kappa_eq_min_induced_blocks': 'Corollary 2.9',
    'kappa_eq_one_of_no_blocks': 'Corollary 2.9 (no blocks)',
    'square_poissonAdmissible_not_convex': 'Example 2.4',
    'exists_two_coordinate_matrix_maximum': 'Lemma 3.1 / Lemma C.1',
    'book_formula': 'Proposition 3.2 (formula (3.3), with the number of pairs)',
    'exists_polynomialTime_book_oracle': 'Proposition 3.2 (rational input, polynomial bit time)',
    'exists_polynomialTime_block_optimizer': 'Theorem 3.4',
    'encodeSolution_ne_nil_and_injective': 'Theorem 3.4 (check: output words are unambiguous)',
    'encodeInstance_injective': 'Theorem 3.4 (check: the input word determines G and w)',
    'length_encodeInstance_le': 'Theorem 3.4 (check: length of the input word)',
    'chordal_four_conditions': 'Theorem 3.5 (equivalences)',
    'ternary_irrational_of_not_bookBlocks': 'Theorem 3.5 (ternary irrational witness)',
    'house_integer_witness': 'Proposition 3.6 (weights and value 20 - 12 sqrt 2)',
    'house_not_universallyRational': 'Proposition 3.6',
    'complete_not_universallyRational': 'Table 1 (complete graphs K_n, n >= 4)',
    'graph_weighted_compatibility_bound': 'Lemma 4.2',
    'graph_poisson_iff_pair_capacities': 'Theorem 4.3',
    'kappa_book': 'Proposition 4.1',
    'kappa_book_no_leaves': 'Proposition 4.1 (book without leaves)',
    'kappa_square_two': 'Theorem 4.6',
    'kappa_square_eq_two_div_max': 'Theorem 4.7 (powered curve)',
    'exists_enclosed_square_threshold': 'Proposition B.1 (threshold enclosure)',
    'kappa_cycleGraph_five': 'Proposition 4.8 (pentagon)',
    'kappa_completeBipartite_fin_two': 'Proposition 4.8 (K_{2,m})',
    'kappa_blocks_matching_two': 'Corollary 4.9',
    'upper_tail_chernoff': 'Corollary 4.10',
    'threshold_finite_iff': 'Proposition 5.1 (finiteness)',
    'threshold_eq_max_induced_blocks': 'Proposition 5.1 (block locality of the threshold)',
    'half_le_kappa_triangleFree': 'Proposition 5.2',
    'exists_compact_rational_law': 'Corollary 5.3 at r = 2 and the compact rational description',
    'compact_table_size': 'Corollary 5.3 (size of the compact description)',
    'kappa_odd_clique': 'Corollary 5.4 (odd cliques)',
    'kappa_K4': 'Corollary 5.4 (K_4)',
    'kappa_K5': 'Corollary 5.4 (K_5)',
    'kappa_clique_transcendental_iff': 'Corollary 5.4 (arithmetic classification)',
    'kappa_eq_largest_clique': 'Corollary 5.5',
    'path_kappa_lt_one': 'Section 2, necessity of r >= 2 after Corollary 2.9',
    'gem_ternary_witness': 'Proposition A.1',
    'gem_not_universallyRational': 'Proposition A.1',
    'gemP_existsUnique_nonneg_root': 'Corollary A.2 (unique nonnegative root)',
    'gemH_irrational_of_nonneg_root': 'Corollary A.2 (irrationality)',
}
assert set(SOURCE) == set(names), set(SOURCE) ^ set(names)

align = ''.join(
    f'    - source: "{SOURCE[n]}"\n      lean: "BlockAllocation.{n}"\n'
    f'      module: "PSDBlockAllocationChallenge"\n      status: "proved"\n' for n in names)

head = open(os.path.join(ROOT, 'scripts', 'formalization.head.yaml.txt'), encoding='utf-8').read()
nmod = sum(f.endswith('.lean') for _, _, fs in os.walk(os.path.join(ROOT, 'PSDBlockAllocation'))
           for f in fs)
head = head.replace('NSTMT', str(len(names))).replace('NMOD', str(nmod))
tail = ('\nacknowledgements: >-\n  Mathlib and the Lean community; Certo for the exported '
        'polynomial identities.\n')
open(os.path.join(ROOT, 'formalization.yaml'), 'w', encoding='utf-8', newline='\n').write(
    head.rstrip('\n') + '\n\nalignment:\n  namespace: "BlockAllocation"\n  statements:\n' + align
    + tail)
print(len(names), 'aligned statements')
