/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Block allocation for sparse semidefinite images: definitions

The definitions used by the statements of `PSDBlockAllocationChallenge` (Paper IV of the PSD
series, *Block allocation for sparse semidefinite images: rational optimization and Poisson
matching laws*, Preprint 1.0). This file is the Challenge without its theorems; the Solution
imports it, so the Challenge and the Solution share the same constants.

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
