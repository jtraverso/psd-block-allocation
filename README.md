# Block allocation for sparse semidefinite images (Paper IV) — Lean formalization

Lean 4 formalization of the main formalized results of

> Juan Pablo Traverso Gianini, *Block allocation for sparse semidefinite images: rational
> optimization and Poisson matching laws*, Paper IV of the PSD series, Preprint 1.0 (December 10,
> 2026). Release `paper-iv-v1.0` of
> [jtraverso/lovasz-theta](https://github.com/jtraverso/lovasz-theta/tree/42bb920360ece109f8959f82b72b53eae06855a9/preprints/PSD-QUADRATIC-IV)
> (commit `42bb920360ece109f8959f82b72b53eae06855a9`). The DOI 10.5281/zenodo.25058093 is
> reserved for this preprint and becomes active when the Zenodo record is published.

Toolchain `leanprover/lean4:v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.
No other dependency.

## Layout

| Module | Content |
|---|---|
| `PSDBlockAllocationSpec` | The definitions of the statements (Mathlib only). Imported by the Solution. |
| `PSDBlockAllocationChallenge` | The same definitions verbatim, plus the 27 statements with `sorry` (Mathlib only). |
| `PSDBlockAllocationSolution` | The 27 statements, proved as thin wrappers over the library `PSDBlockAllocation`. |
| `PSDBlockAllocation/*` | The library (19 modules, namespace `UnifiedPSD`): the Lean snapshot of the Paper IV release, ported to the Lean module system. |

`scripts/gen_challenge_solution.py` regenerates the Challenge, the Solution, the theorem list of
`comparator.json` and `scripts/Axioms.lean.txt` from the Spec and the `scripts/*.lean.txt`
sources. `scripts/ReleaseAudit.lean.txt` is the declaration audit of the release (axioms of every
library declaration).

## Statements (`comparator.json`, namespace `BlockAllocation`)

| Paper | Lean |
|---|---|
| Lemma 2.1 (first moment) | `allocated_barycenter` |
| Section 2.1 (deterministic selection) | `allocated_signed_selection`, `exists_supported_signed_selection` |
| Theorem 2.2 (categorical composition) | `categorical_composition` |
| Section 6 (common allocation principle) | `supported_common_budget_principle` |
| Lemma 2.6 (scalar budget, one Gram cut) | `heterogeneous_rpow_budget`, `exists_gram_cut_split`, `exists_unit_gram_cut_split` |
| Corollary 4.5 | `c4_poisson_iff_capacity` |
| Theorem 4.6 | `c4_budget_seven_eighths_poisson`, `c4_no_law_above_retention`, `c4_gram_seven_eighths_poisson`, `c4_sharp_gram_witness` |
| Proposition 4.1 (lower bound) | `book_one_third_poisson`, `book_power_one_third_poisson` |
| Appendix A (gem, scalar part), Corollary A.2 | `gem_objective_le`, `gemQ_gemH_eq_zero`, `gem_positive_root_endpoint` |
| Appendix C.3 (house, scalar part) | `house_global_sos`, `house_scalar_maximum_from_sos`, `house_scalar_equality_iff`, `house_coordinate_witness` |
| Appendix D (pentagon, `K_{2,m}`) | `c5_four_edge_numerator`, `c5_four_edge_nonneg`, `c5_full_support_nonneg`, `c5_half_cube_nonneg`, `k2m_three_column_nonneg` |

The supported correlation matrices, the vertex budgets and the local laws are explicit inputs.
Not formalized: the recursive PSD block extraction (Lemma 2.6 beyond one cut), the locality
statements Proposition 2.7, Theorem 2.8 and Corollary 2.9, the rational optimization results of
Section 3 at graph level, the general pair-capacity criterion (Theorem 4.3), the powered curve
(Theorem 4.7), Proposition 4.8 and the later corollaries, and the graph-to-scalar and Gram
reductions for the gem, the house, the pentagon and `K_{2,m}`. See `formalization.yaml` for the
exact scope and the deviations from the paper.

## Axioms

Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry` outside the Challenge.

## License

Apache-2.0 (see `LICENSE`). Copyright (c) 2026 Juan Pablo Traverso Gianini.
