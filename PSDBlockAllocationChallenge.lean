/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Block allocation for sparse semidefinite images: Challenge

The definitions and statements formalized from Paper IV (Paper IV of the PSD
series, *Block allocation for sparse semidefinite images: rational optimization and Poisson
matching laws*, Preprint 1.0). The definitions are those of
`PSDBlockAllocationSpec` (verbatim); the statements are proved in `PSDBlockAllocationSolution`.

* `HasPoissonLaw states z`: a finite probability law on outcomes `ω`, each carrying the edge set
  `states ω`, with exact edge marginals `z` and the Poisson product bound
  `E ∏_{e ∈ M} (1 + a_e) ≤ exp (∑_e z_e a_e)` for every `a ≥ 0`.
* `categoricalWeight α`: a vertex chooses piece `b` with probability `α b`, and no piece with
  the remaining probability `1 - ∑ α`; `independentWeight` is the product law of independent
  vertex choices.
* `allocatedCoordinate`, `targetCoordinate`: the allocated edge value (kept from piece `b` iff
  both endpoints chose `b`) and its target `∑_b α_{ub} α_{vb} q^b_e`.
* `gluedState`: the composed matching (local edges kept when every endpoint chose their piece).
* `SupportedCorrelation G R`: `R` is PSD, has unit diagonal and vanishes on non-edges of `G`.
* The four-cycle (`c4State`, `pairCapacity`, `c4GramSquares`), the book (`singleState`,
  `bookSquares`, `bookPowers`), and the scalar functions of the gem (`gemH`, `gemP`, `gemQ`),
  the house (`houseSide`, `houseV`, ...) and the pentagon (`pentagonSlack`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace BlockAllocation

/-! ## Finite Poisson matching laws -/

/-- A finite probability law on `Ω` whose outcome `ω` carries the edge set `states ω`, with exact
edge marginals `z` and the Poisson product bound for every nonnegative test vector. -/
def HasPoissonLaw {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) : Prop :=
  ∃ weight : Ω → ℝ, (∀ ω, 0 ≤ weight ω) ∧ (∑ ω, weight ω = 1) ∧
    (∀ e, (∑ ω, if e ∈ states ω then weight ω else 0) = z e) ∧
    ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ ω, weight ω * ∏ e ∈ states ω, (1 + a e)) ≤ Real.exp (∑ e, z e * a e)

/-- An incidence-based matching predicate: two active edges sharing an incident vertex are
equal. -/
def matchingSupport {V E : Type*} (incident : V → E → Prop) (active : E → Prop) : Prop :=
  ∀ e f, active e → active f → ∀ v, incident v e → incident v f → e = f

/-! ## Categorical allocation -/

/-- The product weight of independent finite local choices. -/
def independentWeight {B S : Type*} [Fintype B] (p : B → S → ℝ) (x : B → S) : ℝ :=
  ∏ b, p b (x b)

/-- Add a `none` choice to complete a subprobability vertex budget. -/
def categoricalWeight {B : Type*} [Fintype B] (α : B → ℝ) : Option B → ℝ
  | none => 1 - ∑ b, α b
  | some b => α b

/-- The allocated coordinate of edge `e` (endpoints `left e`, `right e`): the value `q b e` of
the piece `b` chosen by both endpoints, and `0` if the endpoints chose differently. -/
def allocatedCoordinate {B V E : Type*} [Fintype B] [DecidableEq B] (q : B → E → ℝ)
    (left right : E → V) (choice : V → Option B) (e : E) : ℝ :=
  ∑ b, (if choice (left e) = some b then 1 else 0) *
    (if choice (right e) = some b then 1 else 0) * q b e

/-- The target coordinate `∑_b α_{left e, b} α_{right e, b} q^b_e`. -/
def targetCoordinate {B V E : Type*} [Fintype B] (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (e : E) : ℝ :=
  ∑ b, α (left e) b * α (right e) b * q b e

open Classical in
/-- The composed state: the edges `e` lying in the local state `states b (x b)` of some piece `b`
chosen by every resource vertex of `e`. -/
def gluedState {V E B S : Type*} [Fintype E] (states : B → S → Finset E)
    (resources : E → Finset V) (choice : V → Option B) (x : B → S) : Finset E :=
  Finset.univ.filter fun e => ∃ b, e ∈ states b (x b) ∧ ∀ v ∈ resources e, choice v = some b

/-- A supported correlation matrix of `G`: PSD, unit diagonal, zero on non-edges. -/
def SupportedCorrelation {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Matrix V V ℝ) :
    Prop :=
  R.PosSemidef ∧ (∀ v, R v v = 1) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → R u v = 0

/-! ## The four-cycle -/

/-- The matchings of the four-cycle with edges `0, 1, 2, 3` in cyclic order: the empty
matching, four singletons, and the two opposite pairs. -/
def c4State (ω : Fin 7) : Finset (Fin 4) :=
  match ω.val with
  | 0 => ∅
  | 1 => {0}
  | 2 => {1}
  | 3 => {2}
  | 4 => {3}
  | 5 => {0, 2}
  | _ => {1, 3}

/-- The pair capacity `min (x, y, 2xy)`. -/
def pairCapacity (x y : ℝ) : ℝ := min (min x y) (2 * x * y)

/-- The vector with value `u` on the edges `0, 2` and `v` on the edges `1, 3`. -/
def c4Alternating (u v : ℝ) : Fin 4 → ℝ :=
  fun e => if e = 0 ∨ e = 2 then u else v

/-- Squared edge correlations of four vectors in cyclic order 01, 12, 23, 30. -/
def c4GramSquares {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : Fin 4 → H) (e : Fin 4) : ℝ :=
  match e.val with
  | 0 => (inner ℝ (v 0) (v 1)) ^ 2
  | 1 => (inner ℝ (v 1) (v 2)) ^ 2
  | 2 => (inner ℝ (v 2) (v 3)) ^ 2
  | _ => (inner ℝ (v 3) (v 0)) ^ 2

/-! ## Books -/

/-- Outcomes with at most one edge: `none` is the empty matching. -/
def singleState {E : Type*} : Option E → Finset E
  | none => ∅
  | some e => {e}

/-- The edges of a book with spine `uv` and pages indexed by `ι`: `none` is the spine,
`some (inl i)` and `some (inr i)` are the edges from leaf `i` to `u` and to `v`. -/
abbrev BookEdge (ι : Type*) := Option (Sum ι ι)

/-- Squared Gram coordinates of a book. -/
def bookSquares {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (leaves : ι → H) : BookEdge ι → ℝ
  | none => (inner ℝ u v) ^ 2
  | some (.inl i) => (inner ℝ (leaves i) u) ^ 2
  | some (.inr i) => (inner ℝ (leaves i) v) ^ 2

/-- Powered Gram coordinates `|⟨·,·⟩|^r` of a book. -/
def bookPowers {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (u v : H) (leaves : ι → H) : BookEdge ι → ℝ
  | none => |inner ℝ u v| ^ r
  | some (.inl i) => |inner ℝ (leaves i) u| ^ r
  | some (.inr i) => |inner ℝ (leaves i) v| ^ r

/-! ## The gem -/

/-- `H(λ) = 2 + λ - λ² + 2λ³/(λ+2)²`. -/
def gemH (l : ℝ) : ℝ :=
  2 + l - l ^ 2 + 2 * l ^ 3 / (l + 2) ^ 2

/-- `P(λ) = 2λ⁴ + 9λ³ + 6λ² + 4λ - 8`. -/
def gemP (l : ℝ) : ℝ :=
  2 * l ^ 4 + 9 * l ^ 3 + 6 * l ^ 2 + 4 * l - 8

/-- `Q(v) = 4v⁴ + 171v³ - 1367v² + 3684v - 3436`. -/
def gemQ (v : ℝ) : ℝ :=
  4 * v ^ 4 + 171 * v ^ 3 - 1367 * v ^ 2 + 3684 * v - 3436

/-! ## The house -/

/-- `h = √2`. -/
def houseH : ℝ := Real.sqrt 2
/-- `y = (3h - 4)/2`. -/
def houseY : ℝ := (3 * houseH - 4) / 2
/-- `t_* = h - 1`. -/
def houseT : ℝ := houseH - 1
/-- `V = 20 - 12h`. -/
def houseV : ℝ := 20 - 12 * houseH

/-- `D = p + q + pq`. -/
def houseD (p q : ℝ) : ℝ := p + q + p * q

/-- `B = √(pq(1-p)(1-q))`. -/
def houseB (p q : ℝ) : ℝ :=
  Real.sqrt (p * q * (1 - p) * (1 - q))

/-- The scalar house objective `S(t,p,q) = 3 - pq - D t² + 2 B t`. -/
def houseSide (t p q : ℝ) : ℝ :=
  3 - p * q - houseD p q * t ^ 2 + 2 * houseB p q * t

/-- The Euclidean inner product on `ℝ³`. -/
def houseDot (v w : ℝ × ℝ × ℝ) : ℝ :=
  v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

/-- The five coordinate vectors of the attaining house configuration. -/
def houseU1 : ℝ × ℝ × ℝ :=
  (0, Real.sqrt houseY, Real.sqrt (1 - houseY))

/-- The second witness vector. -/
def houseU2 : ℝ × ℝ × ℝ :=
  (Real.sqrt houseY * Real.sqrt (1 - houseT ^ 2),
    -Real.sqrt houseY * houseT, Real.sqrt (1 - houseY))

/-- The third witness vector. -/
def houseU3 : ℝ × ℝ × ℝ := (1, 0, 0)
/-- The fourth witness vector. -/
def houseU4 : ℝ × ℝ × ℝ :=
  (houseT, Real.sqrt (1 - houseT ^ 2), 0)
/-- The fifth witness vector. -/
def houseU5 : ℝ × ℝ × ℝ := (0, 0, 1)

/-! ## The pentagon -/

/-- The full-support pentagon slack `F₅ = 1 - ∑ z_i + 2 ∑ z_i z_{i+2}` (indices mod 5). -/
def pentagonSlack (a b c d e : ℝ) : ℝ :=
  1 - (a + b + c + d + e) + 2 * (a * c + a * d + b * d + b * e + c * e)

end BlockAllocation

/-! # Statements -/

namespace BlockAllocation

/-! ## Allocation (Section 2: Lemma 2.1, deterministic selection, Theorem 2.2, Lemma 2.6) -/

/-- Heterogeneous power budgets: nonnegative diagonal masses `d b` with total at most one stay
a budget after raising each to its own exponent `p b ≥ 1` (in the paper `p b = r_b / 2`). -/
theorem heterogeneous_rpow_budget {B : Type*} [Fintype B] (d p : B → ℝ)
    (hd : ∀ b, 0 ≤ d b) (hbudget : ∑ b, d b ≤ 1) (hp : ∀ b, 1 ≤ p b) :
    (∀ b, 0 ≤ (d b) ^ (p b)) ∧ (∑ b, (d b) ^ (p b)) ≤ 1 := by
  sorry

/-- Lemma 2.1 (first moment): under independent categorical vertex labels, the expected
allocated coordinate of an edge with distinct endpoints is `∑_b α_{ub} α_{vb} q^b_e`. -/
theorem allocated_barycenter {B V E : Type*} [Fintype B] [Fintype V] [DecidableEq B]
    [DecidableEq V] (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e) (e : E) :
    (∑ choice : V → Option B,
      independentWeight (fun v => categoricalWeight (α v)) choice *
        allocatedCoordinate q left right choice e) =
      targetCoordinate α q left right e := by
  sorry

/-- Deterministic selection: for nonnegative budgets with `∑_b α_{vb} ≤ 1` and every real
(signed) edge weight `w`, some assignment has allocated objective at least the target. -/
theorem allocated_signed_selection {B V E : Type*} [Fintype B] [Fintype V] [Fintype E]
    [DecidableEq B] [DecidableEq V] (α : V → B → ℝ) (q : B → E → ℝ)
    (left right : E → V) (hdistinct : ∀ e, left e ≠ right e)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1) (w : E → ℝ) :
    ∃ choice : V → Option B,
      (∑ e, w e * targetCoordinate α q left right e) ≤
        ∑ e, w e * allocatedCoordinate q left right choice e := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ## The square (Corollary 4.5, Theorem 4.6) -/

/-- Corollary 4.5: a nonnegative vector `z` on the edges of the four-cycle is
Poisson-admissible iff `z₀ + z₁ + z₂ + z₃ - 1 ≤ cap(z₀, z₂) + cap(z₁, z₃)`. -/
theorem c4_poisson_iff_capacity (z : Fin 4 → ℝ) (hz : ∀ e, 0 ≤ z e) :
    HasPoissonLaw c4State z ↔
      z 0 + z 1 + z 2 + z 3 - 1 ≤
        pairCapacity (z 0) (z 2) + pairCapacity (z 1) (z 3) := by
  sorry

/-- Theorem 4.6 (retention): for every point `z` of the matching polytope of the four-cycle
(nonnegative, adjacent sums at most one), `(7/8) z` is Poisson-admissible. -/
theorem c4_budget_seven_eighths_poisson (z : Fin 4 → ℝ)
    (hz : ∀ e, 0 ≤ z e)
    (h01 : z 0 + z 1 ≤ 1) (h12 : z 1 + z 2 ≤ 1)
    (h23 : z 2 + z 3 ≤ 1) (h30 : z 3 + z 0 ≤ 1) :
    HasPoissonLaw c4State (fun e => (7 / 8) * z e) := by
  sorry

/-- Theorem 4.6 (sharpness): for `7/8 < t ≤ 1`, the vector `t (5/7, 2/7, 5/7, 2/7)` is not
Poisson-admissible. -/
theorem c4_no_law_above_retention (t : ℝ) (ht : 7 / 8 < t) (ht1 : t ≤ 1) :
    ¬ HasPoissonLaw c4State (c4Alternating ((5 / 7) * t) ((2 / 7) * t)) := by
  sorry

/-- Theorem 4.6 on `Q₂(C₄)`: for unit vectors with `v₀ ⟂ v₂` and `v₁ ⟂ v₃`, `7/8` of the
squared edge correlations is Poisson-admissible. -/
theorem c4_gram_seven_eighths_poisson {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : Fin 4 → H)
    (hunit : ∀ i, ‖v i‖ = 1)
    (h02 : inner ℝ (v 0) (v 2) = 0) (h13 : inner ℝ (v 1) (v 3) = 0) :
    HasPoissonLaw c4State (fun e => (7 / 8) * c4GramSquares v e) := by
  sorry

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
  sorry

/-! ## Books (Proposition 4.1, lower bound) -/

/-- One third of the squared Gram coordinates of a book (unit spine vectors `u, v`, orthonormal
leaves) is Poisson-admissible, by a law on at most one edge. -/
theorem book_one_third_poisson {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    HasPoissonLaw singleState
      (fun e : BookEdge ι => bookSquares u v leaves e / 3) := by
  sorry

/-- The same for the powered coordinates `|⟨·,·⟩|^r` with real `r ≥ 2`. -/
theorem book_power_one_third_poisson {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r : ℝ) (hr : 2 ≤ r)
    (u v : H) (leaves : ι → H)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hleaves : Orthonormal ℝ leaves) :
    HasPoissonLaw singleState
      (fun e : BookEdge ι => bookPowers r u v leaves e / 3) := by
  sorry

/-! ## The gem (Appendix A, scalar part) -/

/-- The uniform scalar bound of Appendix A.2: every scalar tuple satisfying the displayed
constraints has objective at most `H(λ)`. -/
theorem gem_objective_le (l p q y : ℝ)
    (hl : 0 < l) (hp : 0 ≤ p) (hq : 0 ≤ q) (hy : 0 ≤ y)
    (hpq : y ^ 2 ≤ p * q) (hlp : p ≤ l ^ 2) (hlq : q ≤ l ^ 2)
    (hdet : (l ^ 2 - p) * (l ^ 2 - q) = y ^ 2 * (l + 1) ^ 2) :
    2 - p - q - y ^ 2 + l ≤ gemH l := by
  sorry

/-- The elimination identity (A.10): a root `λ ≠ -2` of `P` gives a root `H(λ)` of `Q`. -/
theorem gemQ_gemH_eq_zero (l : ℝ) (hl : l ≠ -2) (hp : gemP l = 0) :
    gemQ (gemH l) = 0 := by
  sorry

/-- Corollary A.2: `P` has exactly one nonnegative root, and every nonnegative root `λ` has
`13/20 < λ < 2/3`, `9/4 < H(λ) < 5/2` and `H(λ)` irrational. -/
theorem gem_positive_root_endpoint :
    (∃! l : ℝ, 0 ≤ l ∧ gemP l = 0) ∧
    ∀ l : ℝ, 0 ≤ l → gemP l = 0 →
      (13 / 20 < l ∧ l < 2 / 3) ∧ (9 / 4 < gemH l ∧ gemH l < 5 / 2) ∧
        Irrational (gemH l) := by
  sorry

/-! ## The house (Appendix C.3, scalar part) -/

/-- The sum-of-squares identity `D (V - S) = (Dt - B)² + 2q (p - y)² + 2p (q - y)²` on
`0 ≤ p, q ≤ 1`. -/
theorem house_global_sos (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseD p q * (houseV - houseSide t p q) =
      (houseD p q * t - houseB p q) ^ 2 +
        2 * q * (p - houseY) ^ 2 + 2 * p * (q - houseY) ^ 2 := by
  sorry

/-- The scalar house maximum: `S(t,p,q) ≤ V = 20 - 12√2` on `0 ≤ p, q ≤ 1`, attained at
`(t_*, y, y)`, and `V` is irrational. -/
theorem house_scalar_maximum_from_sos :
    (∀ t p q : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      houseSide t p q ≤ houseV) ∧
    houseSide houseT houseY houseY = houseV ∧ Irrational houseV := by
  sorry

/-- The scalar equality case: on `0 ≤ p, q ≤ 1`, `S(t,p,q) = V` iff `(p, q, t) = (y, y, t_*)`. -/
theorem house_scalar_equality_iff (t p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    houseSide t p q = houseV ↔ p = houseY ∧ q = houseY ∧ t = houseT := by
  sorry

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
  sorry

/-! ## Pentagon and width-two certificates (Appendix D) -/

/-- The four-edge pentagon numerator identity `x F₄ = uv + acv + bdu + ad(1 - 3bc)` with
`x = 1 - b - c`, `u = x - a(1-c)`, `v = x - d(1-b)`. -/
theorem c5_four_edge_numerator (a b c d : ℝ) :
    (1 - b - c) * ((1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d) =
      ((1 - b - c) - a * (1 - c)) * ((1 - b - c) - d * (1 - b)) +
        c * a * ((1 - b - c) - d * (1 - b)) +
        b * d * ((1 - b - c) - a * (1 - c)) + a * d * (1 - 3 * b * c) := by
  sorry

/-- The four-edge pentagon inequality `F₄ ≥ 0` for `a, b, c, d ≥ 0` and `x, u, v ≥ 0`,
including the boundary `x = 0`. -/
theorem c5_four_edge_nonneg (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ 1 - b - c)
    (hu : 0 ≤ (1 - b - c) - a * (1 - c))
    (hv : 0 ≤ (1 - b - c) - d * (1 - b)) :
    0 ≤ (1 - b - c) - a * (1 - 2 * c) - d * (1 - 2 * b) + 2 * a * d := by
  sorry

/-- Full support: `F₅ ≥ 0` when all coordinates are nonnegative and all five cyclically adjacent
sums are at most `1/2`. -/
theorem c5_full_support_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hab : a + b ≤ 1 / 2) (hbc : b + c ≤ 1 / 2) (hcd : c + d ≤ 1 / 2)
    (hde : d + e ≤ 1 / 2) (hea : e + a ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  sorry

/-- The half cube: `F₅ ≥ 0` on `[0, 1/2]⁵`. -/
theorem c5_half_cube_nonneg (a b c d e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha1 : a ≤ 1 / 2) (hb1 : b ≤ 1 / 2) (hc1 : c ≤ 1 / 2)
    (hd1 : d ≤ 1 / 2) (he1 : e ≤ 1 / 2) :
    0 ≤ pentagonSlack a b c d e := by
  sorry

/-- The three-column corner for `K_{2,m}`: with `A = a + u`, `B = b + v`,
`1 - A - B + 2AB - 2ab ≥ 0` when `b, v, A ≥ 0`, `A, B ≤ 1` and `a ≤ u`. -/
theorem k2m_three_column_nonneg (a b u v : ℝ)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hA : 0 ≤ a + u)
    (hcapA : a + u ≤ 1) (hcapB : b + v ≤ 1) (hu : a ≤ u) :
    0 ≤ 1 - (a + u) - (b + v) + 2 * (a + u) * (b + v) - 2 * a * b := by
  sorry

end BlockAllocation
