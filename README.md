# Block allocation for sparse semidefinite images (Paper IV) — Lean formalization

Lean 4 formalization of the graph-level results of

> Juan Pablo Traverso Gianini, *Block allocation for sparse semidefinite images: rational
> optimization and Poisson matching laws*, Paper IV of the PSD series, Preprint 1.0.1
> (December 12, 2026). DOI [10.5281/zenodo.25058093](https://doi.org/10.5281/zenodo.25058093).
> Release `paper-iv-v1.0.1` of
> [jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta/tree/ef9f5ba3219f28aa57434b7831ffdf3b8350fb9c/preprints/PSD-QUADRATIC-IV)
> (commit `ef9f5ba3219f28aa57434b7831ffdf3b8350fb9c`).

Toolchain `leanprover/lean4:v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.

## Dependencies (registered Palomar entries, required — not copied)

| Package | Repository @ revision | Used for |
|---|---|---|
| `poisson_matching` | [jtraverso/poisson-matchings](https://github.com/jtraverso/poisson-matchings) @ `22d24d9` (PALOMAR-2026-12-11-000022) | clique series, transcendence, thinning identities |
| `edmonds_matching_polytope` | [jtraverso/edmonds-matching-polytope](https://github.com/jtraverso/edmonds-matching-polytope) @ `94dd85a` (as in PALOMAR-2026-12-10-000051) | matching polytope, PSD powers |
| `chordal_classes` | [jtraverso/chordal-split-threshold-graphs](https://github.com/jtraverso/chordal-split-threshold-graphs) @ `ed65dcd` (PALOMAR-2026-10-18-000006) | Dirac's simplicial vertex theorem |
| `dross` | [jtraverso/dross-fractional-triangle-decomposition](https://github.com/jtraverso/dross-fractional-triangle-decomposition) @ `7720b7b` (PALOMAR-2026-10-15-000008) | max-flow min-cut |
| `baranyai_factorization` | [jtraverso/baranyai-theorem](https://github.com/jtraverso/baranyai-theorem) @ `0ff6d6f` (PALOMAR-2026-11-06-000003) | integral maximum flows |

`DEDUP_REPORT.md` classifies every source module of the release and explains what is shipped,
what is required and what is left out.

## Layout

| Module | Content |
|---|---|
| `PSDBlockAllocationSpec` | The definitions of the statements (Mathlib only). Imported by the Solution; the Challenge repeats them verbatim. |
| `PSDBlockAllocationChallenge` | The same definitions verbatim, plus the 39 statements with `sorry` (Mathlib only). |
| `PSDBlockAllocationSolution` | The 39 statements, proved as thin wrappers over the library (bridges in `BlockAllocation.Bridge`). |
| `PSDBlockAllocation/*` | The library (297 modules, namespace `UnifiedPSD`): the Lean source of the Paper IV 1.0.1 release that does not depend on the vendored LeanPool BeyondBethe and OAI libraries, ported to the Lean module system (header-only, `scripts/PORT-RECORD.json`). |

`scripts/gen_challenge_solution.py` regenerates the Challenge, the Solution, `comparator.json`
and `checks/Axioms.lean.txt` from the Spec, `scripts/statements.lean.txt` and
`scripts/solution_proofs.lean.txt`; `scripts/gen_yaml.py` writes `formalization.yaml`.

## Statements (`comparator.json`, namespace `BlockAllocation`)

| Paper | Lean |
|---|---|
| Theorem 2.2 (graph form) | `poissonAdmissible_allocate` |
| Example 2.4 | `square_poissonAdmissible_not_convex` |
| Lemma 2.5 | `isCompact_poissonAdmissible`, `poissonAdmissible_downward`, `retentionFactors_eq_Icc` |
| Lemma 2.6 | `exists_block_psd_decomposition` |
| Proposition 2.7 | `universallyRational_iff_induced_blocks` |
| Corollary 2.9 (and `r < 2`) | `kappa_eq_min_induced_blocks`, `kappa_eq_one_of_no_blocks`, `path_kappa_lt_one` |
| Lemma 3.1 / C.1 | `exists_two_coordinate_matrix_maximum` |
| Theorem 3.5 | `chordal_four_conditions`, `ternary_irrational_of_not_bookBlocks` |
| Proposition 3.6, Table 1 | `house_integer_witness`, `house_not_universallyRational`, `complete_not_universallyRational` |
| Proposition 4.1 | `kappa_book`, `kappa_book_no_leaves` |
| Lemma 4.2, Theorem 4.3 | `graph_weighted_compatibility_bound`, `graph_poisson_iff_pair_capacities` |
| Theorems 4.6, 4.7, Proposition B.1 | `kappa_square_two`, `kappa_square_eq_two_div_max`, `exists_enclosed_square_threshold` |
| Proposition 4.8, Corollary 4.9 | `kappa_cycleGraph_five`, `kappa_completeBipartite_fin_two`, `kappa_blocks_matching_two` |
| Corollary 4.10 | `upper_tail_chernoff` |
| Propositions 5.1, 5.2 | `threshold_finite_iff`, `threshold_eq_max_induced_blocks`, `half_le_kappa_triangleFree` |
| Corollaries 5.4, 5.5 | `kappa_odd_clique`, `kappa_K4`, `kappa_K5`, `kappa_clique_transcendental_iff`, `kappa_eq_largest_clique` |
| Proposition A.1, Corollary A.2 | `gem_ternary_witness`, `gem_not_universallyRational`, `gemP_existsUnique_nonneg_root`, `gemH_irrational_of_nonneg_root` |

Not in this package: Theorem 3.4 (polynomial-time binary optimizer) and the computed rational
law tables. Their Lean proofs in the release use the vendored LeanPool BeyondBethe /
Complexitylib (registered elsewhere, at another Lean version) and OAI libraries; see
`DEDUP_REPORT.md` §3. See `formalization.yaml` for the exact scope and the deviations from the
paper.

## Axioms

Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` outside the Challenge.

## License

Apache-2.0 (see `LICENSE`). Copyright (c) 2026 Juan Pablo Traverso Gianini.
