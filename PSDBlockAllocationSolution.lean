/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocationSpec
public import PSDBlockAllocation.AllocationPrinciple
public import PSDBlockAllocation.GraphAllocation
public import PSDBlockAllocation.UnifiedPSD.GramSplit
public import PSDBlockAllocation.UnifiedPSD.PoissonRankTwo
public import PSDBlockAllocation.UnifiedPSD.C4Gram
public import PSDBlockAllocation.UnifiedPSD.BookPoisson
public import PSDBlockAllocation.UnifiedPSD.GemAlgebra
public import PSDBlockAllocation.GemPolynomial
public import PSDBlockAllocation.GemPositiveRoot
public import PSDBlockAllocation.HouseScalar
public import PSDBlockAllocation.HouseCertificate
public import PSDBlockAllocation.RetentionCertificates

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

/-! ## Bridges to the library `PSDBlockAllocation` (namespace `UnifiedPSD`) -/

namespace BlockAllocation

section Bridges

theorem hasPoissonLaw_iff {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) :
    HasPoissonLaw states z ↔
      Nonempty (UnifiedPSD.PoissonRankTwo.FinitePoissonLaw states z) := by
  constructor
  · rintro ⟨w, h0, h1, h2, h3⟩
    exact ⟨⟨w, h0, h1, h2, h3⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.weight, L.nonneg, L.normalized, L.marginal, L.poisson⟩

theorem gluedState_eq {V E B S : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype B] [DecidableEq B] [Fintype S]
    (states : B → S → Finset E) (resources : E → Finset V)
    (choice : V → Option B) (x : B → S) :
    gluedState states resources choice x =
      UnifiedPSD.MatchingGenerating.gluedState states resources choice x := by
  ext e
  rw [UnifiedPSD.MatchingGenerating.gluedState_mem_iff]
  simp [gluedState]

theorem c4State_eq : c4State = UnifiedPSD.PoissonRankTwo.c4State := by
  funext ω
  fin_cases ω <;> rfl

theorem c4GramSquares_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin 4 → H) : c4GramSquares v = UnifiedPSD.C4Gram.c4GramSquares v := by
  funext e
  fin_cases e <;> rfl

theorem singleState_eq {E : Type*} [Fintype E] [DecidableEq E] :
    (singleState : Option E → Finset E) = UnifiedPSD.BookPoisson.singleState := by
  funext ω
  cases ω <;> rfl

theorem bookSquares_eq {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) (leaves : ι → H) :
    bookSquares u v leaves = UnifiedPSD.BookPoisson.bookSquares u v leaves := by
  funext e
  rcases e with _ | i | i <;> rfl

theorem bookPowers_eq {ι H : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (r : ℝ) (u v : H) (leaves : ι → H) :
    bookPowers r u v leaves = UnifiedPSD.BookPoisson.bookPowers r u v leaves := by
  funext e
  rcases e with _ | i | i <;> rfl

end Bridges

end BlockAllocation

/-! # Statements -/

namespace BlockAllocation

/-! ## Allocation (Section 2: Lemma 2.1, deterministic selection, Theorem 2.2, Lemma 2.6) -/

/-- Heterogeneous power budgets: nonnegative diagonal masses `d b` with total at most one stay
a budget after raising each to its own exponent `p b ≥ 1` (in the paper `p b = r_b / 2`). -/
theorem heterogeneous_rpow_budget {B : Type*} [Fintype B] (d p : B → ℝ)
    (hd : ∀ b, 0 ≤ d b) (hbudget : ∑ b, d b ≤ 1) (hp : ∀ b, 1 ≤ p b) :
    (∀ b, 0 ≤ (d b) ^ (p b)) ∧ (∑ b, (d b) ^ (p b)) ≤ 1 := by
  exact UnifiedPSD.AllocationPrinciple.heterogeneous_rpow_budget d p hd hbudget hp

/-- Lemma 2.1 (first moment): under independent categorical vertex labels, the expected
allocated coordinate of an edge with distinct endpoints is `∑_b α_{ub} α_{vb} q^b_e`. -/
theorem allocated_barycenter {B V E : Type*} [Fintype B] [Fintype V] [DecidableEq B]
    [DecidableEq V] (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    (∑ choice : V → Option B,
      independentWeight (fun v => categoricalWeight (α v)) choice *
        allocatedCoordinate q left right choice e) =
      targetCoordinate α q left right e := by
  exact UnifiedPSD.AllocationPrinciple.allocated_barycenter α q left right hdistinct e

/-- Deterministic selection: for nonnegative budgets with `∑_b α_{vb} ≤ 1` and every real
(signed) edge weight `w`, some assignment has allocated objective at least the target. -/
theorem allocated_signed_selection {B V E : Type*} [Fintype B] [Fintype V] [Fintype E]
    [DecidableEq B] [DecidableEq V] (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1) (w : E → ℝ) :
    ∃ choice : V → Option B,
      (∑ e, w e * targetCoordinate α q left right e) ≤
        ∑ e, w e * allocatedCoordinate q left right choice e := by
  exact UnifiedPSD.AllocationPrinciple.allocated_signed_selection α q left right hdistinct
    hα hbudget w

/-- Theorem 2.2 (categorical composition): local Poisson matching laws with marginals `z b`,
supported on matchings, compose through the categorical vertex labels into a Poisson law with
exact marginals `∑_b α_{ub} α_{vb} z^b_e`, all of whose outcomes are matchings. -/
theorem categorical_composition {B V E S : Type*} [Fintype B] [Fintype V] [Fintype E]
    [Fintype S] [DecidableEq B] [DecidableEq V] [DecidableEq E] (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (states : B → S → Finset E) (left right : E → V)
    (hdistinct : ∀ e, left e ≠ right e)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (z : B → E → ℝ) (laws : ∀ b, HasPoissonLaw (states b) (z b)) :
    HasPoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (targetCoordinate α z left right) ∧
    ∀ ω : (V → Option B) × (B → S),
      matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
        (fun e => e ∈ gluedState states (fun e => {left e, right e}) ω.1 ω.2) := by
  have hl : ∀ b, Nonempty (UnifiedPSD.PoissonRankTwo.FinitePoissonLaw (states b) (z b)) :=
    fun b => (hasPoissonLaw_iff _ _).1 (laws b)
  refine ⟨?_, ?_⟩
  · simp only [gluedState_eq, hasPoissonLaw_iff]
    exact ⟨UnifiedPSD.AllocationPrinciple.allocatedPoissonLaw α hα hbudget states left right
      hdistinct hmatch z (fun b => Classical.choice (hl b))⟩
  · intro ω
    simp only [gluedState_eq]
    exact UnifiedPSD.MatchingGenerating.gluedState_matching states (fun e => {left e, right e})
      hmatch ω.1 ω.2

/-- Signed selection by an actual supported correlation matrix: for supplied supported
correlation matrices `R b` of `G` and budgets `α`, some supported correlation matrix `T` of
`G` has signed squared objective at least the allocated target. -/
theorem exists_supported_signed_selection {B V E : Type*} [Fintype B] [Fintype V]
    [Fintype E] [DecidableEq B] [DecidableEq V] (G : SimpleGraph V)
    (R : B → Matrix V V ℝ) (hR : ∀ b, SupportedCorrelation G (R b))
    (α : V → B → ℝ) (hα : ∀ v b, 0 ≤ α v b)
    (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (w : E → ℝ) :
    ∃ T : Matrix V V ℝ, SupportedCorrelation G T ∧
      (∑ e, w e * targetCoordinate α
        (fun b e => (R b (left e) (right e)) ^ 2) left right e) ≤
      ∑ e, w e * (T (left e) (right e)) ^ 2 := by
  exact UnifiedPSD.GraphAllocation.exists_supported_signed_selection G R hR α hα hbudget
    left right hdistinct w

/-- The common budget principle: the same supplied matrices and budgets give a feasible signed
selection, a composed Poisson law with marginals `∑_b α_{ub} α_{vb} ρ_b (R^b_e)²` from local
laws with marginals `ρ_b (R^b_e)²`, and matching support of every composed outcome. -/
theorem supported_common_budget_principle {B V E S : Type*} [Fintype B] [Fintype V]
    [Fintype E] [Fintype S] [DecidableEq B] [DecidableEq V] [DecidableEq E]
    (G : SimpleGraph V) (R : B → Matrix V V ℝ)
    (hR : ∀ b, SupportedCorrelation G (R b))
    (α : V → B → ℝ) (hα : ∀ v b, 0 ≤ α v b)
    (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (states : B → S → Finset E)
    (hmatch : ∀ b s, matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
      (fun e => e ∈ states b s))
    (ρ : B → ℝ)
    (laws : ∀ b, HasPoissonLaw (states b)
      (fun e => ρ b * (R b (left e) (right e)) ^ 2)) (w : E → ℝ) :
    (∃ T : Matrix V V ℝ, SupportedCorrelation G T ∧
      (∑ e, w e * targetCoordinate α
        (fun b e => (R b (left e) (right e)) ^ 2) left right e) ≤
        ∑ e, w e * (T (left e) (right e)) ^ 2) ∧
    HasPoissonLaw
      (fun ω : (V → Option B) × (B → S) =>
        gluedState states (fun e => {left e, right e}) ω.1 ω.2)
      (targetCoordinate α (fun b e => ρ b * (R b (left e) (right e)) ^ 2) left right) ∧
    (∀ ω : (V → Option B) × (B → S),
      matchingSupport (fun v e => v ∈ ({left e, right e} : Finset V))
        (fun e => e ∈ gluedState states (fun e => {left e, right e}) ω.1 ω.2)) := by
  have hl : ∀ b, Nonempty (UnifiedPSD.PoissonRankTwo.FinitePoissonLaw (states b)
      (fun e => ρ b * (R b (left e) (right e)) ^ 2)) :=
    fun b => (hasPoissonLaw_iff _ _).1 (laws b)
  obtain ⟨h1, h2, h3⟩ := UnifiedPSD.GraphAllocation.supported_common_budget_principle G R hR
    α hα hbudget left right hdistinct states hmatch ρ (fun b => Classical.choice (hl b)) w
  refine ⟨h1, ?_, ?_⟩
  · simp only [gluedState_eq, hasPoissonLaw_iff]
    exact h2
  · simp only [gluedState_eq]
    exact h3

/-! ## Gram split at a cut vertex (Lemma 2.6, one cut) -/

/-- A cut-vertex Gram split: if the families `U` and `W` are orthogonal, every `x` splits as
`p + q` with `p` in the span of `U`, `q ⟂ U`, `p ⟂ W`, preserving the inner products of `x`
with `U` (by `p`) and with `W` (by `q`), and `‖p‖² + ‖q‖² = ‖x‖²`. -/
theorem exists_gram_cut_split {ι κ H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) :
    ∃ p q : H,
      x = p + q ∧ p ∈ Submodule.span ℝ (Set.range U) ∧
      (∀ i, inner ℝ q (U i) = 0) ∧
      (∀ j, inner ℝ p (W j) = 0) ∧
      (∀ i, inner ℝ p (U i) = inner ℝ x (U i)) ∧
      (∀ j, inner ℝ q (W j) = inner ℝ x (W j)) ∧
      inner ℝ p q = 0 ∧ ‖p‖ ^ 2 + ‖q‖ ^ 2 = ‖x‖ ^ 2 := by
  exact UnifiedPSD.GramSplit.exists_gram_cut_split U W x hcross

/-- The unit version: for `‖x‖ = 1` the two diagonal budgets `‖p‖², ‖q‖²` are nonnegative and
sum to one. -/
theorem exists_unit_gram_cut_split {ι κ H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : ι → H) (W : κ → H) (x : H)
    (hcross : ∀ i j, inner ℝ (U i) (W j) = 0) (hx : ‖x‖ = 1) :
    ∃ p q : H,
      x = p + q ∧
      (∀ i, inner ℝ q (U i) = 0) ∧
      (∀ j, inner ℝ p (W j) = 0) ∧
      (∀ i, inner ℝ p (U i) = inner ℝ x (U i)) ∧
      (∀ j, inner ℝ q (W j) = inner ℝ x (W j)) ∧
      inner ℝ p q = 0 ∧
      0 ≤ ‖p‖ ^ 2 ∧ 0 ≤ ‖q‖ ^ 2 ∧
      ‖p‖ ^ 2 + ‖q‖ ^ 2 = 1 ∧ ‖p‖ ^ 2 ≤ 1 ∧ ‖q‖ ^ 2 ≤ 1 := by
  exact UnifiedPSD.GramSplit.exists_unit_gram_cut_split U W x hcross hx

/-! ## The square (Corollary 4.5, Theorem 4.6) -/

/-- Corollary 4.5: a nonnegative vector `z` on the edges of the four-cycle is
Poisson-admissible iff `z₀ + z₁ + z₂ + z₃ - 1 ≤ cap(z₀, z₂) + cap(z₁, z₃)`. -/
theorem c4_poisson_iff_capacity (z : Fin 4 → ℝ) (hz : ∀ e, 0 ≤ z e) :
    HasPoissonLaw c4State z ↔
      z 0 + z 1 + z 2 + z 3 - 1 ≤
        pairCapacity (z 0) (z 2) + pairCapacity (z 1) (z 3) := by
  rw [c4State_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.PoissonRankTwo.c4_poisson_iff_capacity z hz

/-- Theorem 4.6 (retention): for every point `z` of the matching polytope of the four-cycle
(nonnegative, adjacent sums at most one), `(7/8) z` is Poisson-admissible. -/
theorem c4_budget_seven_eighths_poisson (z : Fin 4 → ℝ)
    (hz : ∀ e, 0 ≤ z e)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1) :
    HasPoissonLaw c4State (fun e => (7 / 8) * z e) := by
  rw [c4State_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.C4Gram.c4_budget_seven_eighths_poisson z hz h01 h12 h23 h30

/-- Theorem 4.6 (sharpness): for `7/8 < t ≤ 1`, the vector `t (5/7, 2/7, 5/7, 2/7)` is not
Poisson-admissible. -/
theorem c4_no_law_above_retention (t : ℝ) (ht : 7 / 8 < t) (ht1 : t ≤ 1) :
    ¬ HasPoissonLaw c4State (c4Alternating ((5 / 7) * t) ((2 / 7) * t)) := by
  rw [c4State_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.PoissonRankTwo.c4_no_law_above_retention t ht ht1

/-- Theorem 4.6 on `Q₂(C₄)`: for unit vectors with `v₀ ⟂ v₂` and `v₁ ⟂ v₃`, `7/8` of the
squared edge correlations is Poisson-admissible. -/
theorem c4_gram_seven_eighths_poisson {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : Fin 4 → H)
    (hunit : ∀ i, ‖v i‖ = 1)
    (h02 : inner ℝ (v 0) (v 2) = 0) (h13 : inner ℝ (v 1) (v 3) = 0) :
    HasPoissonLaw c4State (fun e => (7 / 8) * c4GramSquares v e) := by
  rw [c4State_eq, c4GramSquares_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.C4Gram.c4_gram_seven_eighths_poisson v hunit h02 h13

/-- Theorem 4.6 (sharp Gram witness): from any orthonormal pair there are unit vectors on the
four-cycle with squared correlations `(5/7, 2/7, 5/7, 2/7)` such that no factor `t ∈ (7/8, 1]`
of them is Poisson-admissible. -/
theorem c4_sharp_gram_witness {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e f : H) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : inner ℝ e f = 0) :
    ∃ v : Fin 4 → H,
      (∀ i, ‖v i‖ = 1) ∧
      inner ℝ (v 0) (v 2) = 0 ∧ inner ℝ (v 1) (v 3) = 0 ∧
      c4GramSquares v = c4Alternating (5 / 7) (2 / 7) ∧
      ∀ t : ℝ, 7 / 8 < t → t ≤ 1 →
        ¬ HasPoissonLaw c4State (fun i => t * c4GramSquares v i) := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := UnifiedPSD.C4Gram.c4_sharp_gram_witness e f he hf hef
  refine ⟨v, h1, h2, h3, ?_, ?_⟩
  · rw [c4GramSquares_eq]
    exact h4
  · intro t ht ht1
    rw [c4State_eq, c4GramSquares_eq, hasPoissonLaw_iff]
    exact h5 t ht ht1

/-! ## Books (Proposition 4.1, lower bound) -/

/-- One third of the squared Gram coordinates of a book (unit spine vectors `u, v`, orthonormal
leaves) is Poisson-admissible, by a law on at most one edge. -/
theorem book_one_third_poisson {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    HasPoissonLaw singleState
      (fun e : BookEdge ι => bookSquares u v leaves e / 3) := by
  rw [singleState_eq, bookSquares_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.BookPoisson.book_one_third_poisson u v leaves hu hv hleaves

/-- The same for the powered coordinates `|⟨·,·⟩|^r` with real `r ≥ 2`. -/
theorem book_power_one_third_poisson {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) (hr : 2 ≤ r)
    (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    HasPoissonLaw singleState
      (fun e : BookEdge ι => bookPowers r u v leaves e / 3) := by
  rw [singleState_eq, bookPowers_eq, hasPoissonLaw_iff]
  exact UnifiedPSD.BookPoisson.book_power_one_third_poisson r hr u v leaves hu hv hleaves

/-! ## The gem (Appendix A, scalar part) -/

/-- The uniform scalar bound of Appendix A.2: every scalar tuple satisfying the displayed
constraints has objective at most `H(λ)`. -/
theorem gem_objective_le (l p q y : ℝ)
    (hl : 0 < l) (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hpq : y ^ 2 ≤ p * q) (hlp : p ≤ l ^ 2) (hlq : q ≤ l ^ 2)
    (hdet : (l ^ 2 - p) * (l ^ 2 - q) = y ^ 2 * (l + 1) ^ 2) :
    2 - p - q - y ^ 2 + l ≤ gemH l := by
  exact UnifiedPSD.GemAlgebra.gem_objective_le l p q y hl hp hq hy hpq hlp hlq hdet

/-- The elimination identity (A.10): a root `λ ≠ -2` of `P` gives a root `H(λ)` of `Q`. -/
theorem gemQ_gemH_eq_zero (l : ℝ) (hl : l ≠ -2) (hp : gemP l = 0) :
    gemQ (gemH l) = 0 := by
  exact UnifiedPSD.GemPolynomial.gemQ_gemH_eq_zero l hl hp

/-- Corollary A.2: `P` has exactly one nonnegative root, and every nonnegative root `λ` has
`13/20 < λ < 2/3`, `9/4 < H(λ) < 5/2` and `H(λ)` irrational. -/
theorem gem_positive_root_endpoint :
    (∃! l : ℝ, 0 ≤ l ∧ gemP l = 0) ∧
    ∀ l : ℝ, 0 ≤ l → gemP l = 0 →
      (13 / 20 < l ∧ l < 2 / 3) ∧ (9 / 4 < gemH l ∧ gemH l < 5 / 2) ∧
        Irrational (gemH l) := by
  refine ⟨UnifiedPSD.GemPositiveRoot.gemP_existsUnique_nonneg_root,
    fun l hl hp => ⟨?_, ?_, ?_⟩⟩
  · exact UnifiedPSD.GemPositiveRoot.gemP_nonneg_root_bracket l hl hp
  · exact UnifiedPSD.GemPositiveRoot.gemP_nonneg_root_value_bracket l hl hp
  · exact UnifiedPSD.GemPositiveRoot.gemH_irrational_of_nonneg_root l hl hp

/-! ## The house (Appendix C.3, scalar part) -/

/-- The sum-of-squares identity `D (V - S) = (Dt - B)² + 2q (p - y)² + 2p (q - y)²` on
`0 ≤ p, q ≤ 1`. -/
theorem house_global_sos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseD p q * (houseV - houseSide t p q) =
      (houseD p q * t - houseB p q) ^ 2 +
        2 * q * (p - houseY) ^ 2 + 2 * p * (q - houseY) ^ 2 := by
  exact UnifiedPSD.HouseCertificate.house_global_sos t p q hp0 hp1 hq0 hq1

/-- The scalar house maximum: `S(t,p,q) ≤ V = 20 - 12√2` on `0 ≤ p, q ≤ 1`, attained at
`(t_*, y, y)`, and `V` is irrational. -/
theorem house_scalar_maximum_from_sos :
    (∀ t p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      houseSide t p q ≤ houseV) ∧
    houseSide houseT houseY houseY = houseV ∧ Irrational houseV := by
  exact UnifiedPSD.HouseCertificate.house_scalar_maximum_from_sos

/-- The scalar equality case: on `0 ≤ p, q ≤ 1`, `S(t,p,q) = V` iff `(p, q, t) = (y, y, t_*)`. -/
theorem house_scalar_equality_iff (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseSide t p q = houseV ↔ p = houseY ∧ q = houseY ∧ t = houseT := by
  exact UnifiedPSD.HouseCertificate.house_scalar_equality_iff t p q hp0 hp1 hq0 hq1

/-- The attaining house configuration: five unit vectors in `ℝ³`, orthogonal on the four
non-edges `13, 24, 35, 45`, with objective
`-⟨u₁,u₂⟩² + ⟨u₁,u₄⟩² + ⟨u₂,u₃⟩² + 2⟨u₁,u₅⟩² + 2⟨u₂,u₅⟩² = V`. -/
theorem house_coordinate_witness :
    (houseDot houseU1 houseU1 = 1 ∧ houseDot houseU2 houseU2 = 1 ∧
      houseDot houseU3 houseU3 = 1 ∧ houseDot houseU4 houseU4 = 1 ∧
      houseDot houseU5 houseU5 = 1) ∧
    (houseDot houseU1 houseU3 = 0 ∧ houseDot houseU2 houseU4 = 0 ∧
      houseDot houseU3 houseU5 = 0 ∧ houseDot houseU4 houseU5 = 0) ∧
    -(houseDot houseU1 houseU2) ^ 2 + (houseDot houseU1 houseU4) ^ 2 +
      (houseDot houseU2 houseU3) ^ 2 + 2 * (houseDot houseU1 houseU5) ^ 2 +
      2 * (houseDot houseU2 houseU5) ^ 2 = houseV := by
  exact ⟨UnifiedPSD.HouseScalar.house_coordinate_unit_norms,
    UnifiedPSD.HouseScalar.house_coordinate_nonedges,
    UnifiedPSD.HouseScalar.house_coordinate_objective⟩

/-! ## Pentagon and width-two certificates (Appendix D) -/

/-- The four-edge pentagon numerator identity `x F₄ = uv + acv + bdu + ad(1 - 3bc)` with
`x = 1 - b - c`, `u = x - a(1-c)`, `v = x - d(1-b)`. -/
theorem c5_four_edge_numerator (a b c d : ℝ) :
    (1 - b - c) * ((1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d) =
      ((1 - b - c) - a * (1 - c)) * ((1 - b - c) - d * (1 - b)) +
        c * a * ((1 - b - c) - d * (1 - b)) +
        b * d * ((1 - b - c) - a * (1 - c)) + a * d * (1 - 3 * b * c) := by
  exact UnifiedPSD.RetentionCertificates.c5_four_edge_numerator a b c d

/-- The four-edge pentagon inequality `F₄ ≥ 0` for `a, b, c, d ≥ 0` and `x, u, v ≥ 0`,
including the boundary `x = 0`. -/
theorem c5_four_edge_nonneg (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ 1 - b - c)
    (hu : 0 ≤ (1 - b - c) - a * (1 - c))
    (hv : 0 ≤ (1 - b - c) - d * (1 - b)) :
    0 ≤ (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d := by
  exact UnifiedPSD.RetentionCertificates.c5_four_edge_nonneg a b c d ha hb hc hd hx hu hv

/-- Full support: `F₅ ≥ 0` when all coordinates are nonnegative and all five cyclically adjacent
sums are at most `1/2`. -/
theorem c5_full_support_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a + b ≤ 1 / 2) (hbc : b + c ≤ 1 / 2) (hcd : c + d ≤ 1 / 2)
    (hde : d + e ≤ 1 / 2) (hea : e + a ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  exact UnifiedPSD.RetentionCertificates.c5_full_support_nonneg a b c d e ha hb hc hd he
    hab hbc hcd hde hea

/-- The half cube: `F₅ ≥ 0` on `[0, 1/2]⁵`. -/
theorem c5_half_cube_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1 / 2) (hb1 : b ≤ 1 / 2) (hc1 : c ≤ 1 / 2)
    (hd1 : d ≤ 1 / 2) (he1 : e ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  exact UnifiedPSD.RetentionCertificates.c5_half_cube_nonneg a b c d e ha hb hc hd he
    ha1 hb1 hc1 hd1 he1

/-- The three-column corner for `K_{2,m}`: with `A = a + u`, `B = b + v`,
`1 - A - B + 2AB - 2ab ≥ 0` when `b, v, A ≥ 0`, `A, B ≤ 1` and `a ≤ u`. -/
theorem k2m_three_column_nonneg (a b u v : ℝ)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hA : 0 ≤ a + u)
    (hcapA : a + u ≤ 1) (hcapB : b + v ≤ 1) (hu : a ≤ u) :
    0 ≤ 1 - (a + u) - (b + v) + 2 * (a + u) * (b + v) - 2 * a * b := by
  exact UnifiedPSD.RetentionCertificates.k2m_three_column_nonneg a b u v hb hv hA hcapA hcapB hu

end BlockAllocation
