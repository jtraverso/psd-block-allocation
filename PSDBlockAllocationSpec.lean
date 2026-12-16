/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Block allocation for sparse semidefinite images: definitions

Paper IV of the PSD series, *Block allocation for sparse semidefinite images: rational
optimization and Poisson matching laws*, Preprint 1.0.1 (doi:10.5281/zenodo.25058093).
This file holds the definitions used by the statements of `PSDBlockAllocationChallenge`, which
repeats them verbatim; the Solution imports this file. Everything is stated with Mathlib only.

`G` is a finite simple graph on a finite type `V`; edge vectors are indexed by `G.edgeSet`, and
`edgeLeft G e`, `edgeRight G e` are the two endpoints of the edge `e` (a fixed representative of
the unordered pair).

* `HasPoissonLaw states z`: a finite probability law on outcomes `ω`, each carrying the edge set
  `states ω`, with exact edge marginals `z` and the Poisson product bound
  `E ∏_{e ∈ M} (1 + a_e) ≤ exp (∑_e z_e a_e)` for every `a ≥ 0`.
* `PoissonAdmissible G z`: `z` has a finite Poisson law supported on the matchings of `G`.
* `SupportedCorrelation G R`: `R` is PSD, has unit diagonal and vanishes on non-edges of `G`.
* `phi G w = sup_R ∑_e w_e R_e²` over supported correlations; `UniversallyRational G`: `phi G w`
  is rational for every rational weight vector `w`; `RationalOptimizers G`: for every rational
  `w` some optimal supported correlation has rational squared entries.
* `kappa G r`: the retention constant of the powered image `{(|R_e|^r)_e}`, the supremum of the
  factors `t ∈ [0, 1]` such that `t · x` is Poisson-admissible for every `x` in the image;
  `fullRetentionThreshold G`: the infimum of the exponents `r ≥ 2` with `kappa G r = 1`.
* `blocks G S`: the blocks of `G` inside `S` (maximal vertex sets of size at least two with no
  separation of order at most one).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace BlockAllocation

/-! ## Finite Poisson matching laws -/

/-- A finite probability weight on `Ω` whose outcome `ω` carries the edge set `states ω`, with
exact edge marginals `z` and the Poisson product bound for every nonnegative test vector. -/
def IsPoissonWeight {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) (weight : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ weight ω) ∧ (∑ ω, weight ω = 1) ∧
    (∀ e, (∑ ω, if e ∈ states ω then weight ω else 0) = z e) ∧
    ∀ a : E → ℝ, (∀ e, 0 ≤ a e) →
      (∑ ω, weight ω * ∏ e ∈ states ω, (1 + a e)) ≤ Real.exp (∑ e, z e * a e)

/-- Existence of a finite Poisson law with marginals `z`. -/
def HasPoissonLaw {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) : Prop :=
  ∃ weight : Ω → ℝ, IsPoissonWeight states z weight

section Graphs

variable {V : Type*}

/-- The first endpoint of an edge. -/
def edgeLeft (G : SimpleGraph V) (e : G.edgeSet) : V := e.val.out.1

/-- The second endpoint of an edge. -/
def edgeRight (G : SimpleGraph V) (e : G.edgeSet) : V := e.val.out.2

/-- Two edges are compatible when they share no endpoint. -/
def EdgeCompatible [DecidableEq V] (G : SimpleGraph V) (e f : G.edgeSet) : Prop :=
  Disjoint e.val.toFinset f.val.toFinset

instance [DecidableEq V] (G : SimpleGraph V) : DecidableRel (EdgeCompatible G) := fun e f =>
  inferInstanceAs (Decidable (Disjoint e.val.toFinset f.val.toFinset))

/-- A finite set of edges is a matching when its edges are pairwise compatible. -/
def IsMatching [DecidableEq V] (G : SimpleGraph V) (s : Finset G.edgeSet) : Prop :=
  (s : Set G.edgeSet).Pairwise (EdgeCompatible G)

/-- The matchings of `G`. -/
def MatchingState [DecidableEq V] (G : SimpleGraph V) := {s : Finset G.edgeSet // IsMatching G s}

variable [Fintype V] [DecidableEq V]

instance (G : SimpleGraph V) [DecidableRel G.Adj] : Fintype (MatchingState G) :=
  @Subtype.fintype _ (IsMatching G) (fun _ => Classical.propDecidable _) _

/-- `z` is the marginal vector of a finite Poisson law on the matchings of `G`. -/
def PoissonAdmissible (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ) : Prop :=
  HasPoissonLaw (fun s : MatchingState G => s.val) z

/-- The matching number of `G`. -/
def matchingNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (@Finset.filter _ (IsMatching G) (fun _ => Classical.propDecidable _)
    (Finset.univ : Finset (Finset G.edgeSet))).sup Finset.card

/-- A supported correlation matrix of `G`: PSD, unit diagonal, zero on non-edges. -/
def SupportedCorrelation (G : SimpleGraph V) (R : Matrix V V ℝ) : Prop :=
  R.PosSemidef ∧ (∀ v, R v v = 1) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → R u v = 0

/-- The weighted squared objective `∑_e w_e R_e²`. -/
def objective (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ)
    (R : Matrix V V ℝ) : ℝ :=
  ∑ e, w e * (R (edgeLeft G e) (edgeRight G e)) ^ 2

/-- The optimum `φ_G(w)` over supported correlations. -/
def phi (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) : ℝ :=
  sSup (objective G w '' {R | SupportedCorrelation G R})

/-- `φ_G(w)` is rational for every rational weight vector. -/
def UniversallyRational (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ w : G.edgeSet → ℚ, ∃ q : ℚ, phi G (fun e => (w e : ℝ)) = (q : ℝ)

/-- Every rational weight vector has an optimal supported correlation whose squared entries are
all rational. -/
def RationalOptimizers (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ w : G.edgeSet → ℚ, ∃ R : Matrix V V ℝ,
    SupportedCorrelation G R ∧ (∀ u v, ∃ q : ℚ, R u v ^ 2 = (q : ℝ)) ∧
      objective G (fun e => (w e : ℝ)) R = phi G (fun e => (w e : ℝ))

/-- Some weight vector with entries in `{-1, 0, 1}` has an irrational optimum. -/
def TernaryIrrationalWitness (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ w : G.edgeSet → ℚ, (∀ e, w e ∈ ({-1, 0, 1} : Set ℚ)) ∧
    Irrational (phi G (fun e => (w e : ℝ)))

/-- The powered edge vector `(|R_e|^r)_e`. -/
def poweredEdge (G : SimpleGraph V) (R : Matrix V V ℝ) (r : ℝ) (e : G.edgeSet) : ℝ :=
  |R (edgeLeft G e) (edgeRight G e)| ^ r

/-- The powered image `Q_r(G)` (not convexified). -/
def poweredImage (G : SimpleGraph V) (r : ℝ) : Set (G.edgeSet → ℝ) :=
  {x | ∃ R : Matrix V V ℝ, SupportedCorrelation G R ∧ poweredEdge G R r = x}

/-- The retention factors of a set `Q` of edge vectors. -/
def retentionFactors (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Set (G.edgeSet → ℝ)) :
    Set ℝ :=
  {t | 0 ≤ t ∧ t ≤ 1 ∧ ∀ x ∈ Q, PoissonAdmissible G (fun e => t * x e)}

/-- The retention constant `κ_r(G)` of the powered image. -/
def kappa (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) : ℝ :=
  sSup (retentionFactors G (poweredImage G r))

/-- The exponents `r ≥ 2` with full retention. -/
def fullRetentionExponents (G : SimpleGraph V) [DecidableRel G.Adj] : Set ℝ :=
  {r | 2 ≤ r ∧ kappa G r = 1}

/-- The full-retention threshold `r*(G) ∈ [0, ∞]`. -/
def fullRetentionThreshold (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' fullRetentionExponents G)

/-- `M` vanishes outside the rows and columns indexed by `S`. -/
def RowSupported (M : Matrix V V ℝ) (S : Finset V) : Prop :=
  ∀ u, u ∉ S → ∀ v, M u v = 0

/-- `M` vanishes on the non-edges of `G`. -/
def GraphSupported (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  ∀ u v, u ≠ v → ¬ G.Adj u v → M u v = 0

/-- Compatible edges, for the pair masses below. -/
def HasFeasiblePairMasses (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ) :
    Prop :=
  ∃ q : G.edgeSet → G.edgeSet → ℝ, (∀ e f, q e f = q f e) ∧
    (∀ e f, ¬ EdgeCompatible G e f → q e f = 0) ∧ (∀ e f, 0 ≤ q e f) ∧
    (∀ e f, q e f ≤ 2 * z e * z f) ∧ (∀ e, ∑ f, q e f ≤ z e) ∧
    (∑ e, z e) - 1 ≤ (∑ e, ∑ f, q e f) / 2

end Graphs

/-! ## Blocks -/

section Blocks

variable {V : Type*} [DecidableEq V]

/-- `S` has no separation of order at most one: no two proper subsets `left`, `right` of `S`
with union `S`, at most one common vertex, and no edge between `left \ right` and
`right \ left`. -/
def Irreducible (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ ∃ left right : Finset V, left ⊂ S ∧ right ⊂ S ∧ left ∪ right = S ∧
    (left ∩ right).card ≤ 1 ∧
    ∀ u ∈ left, u ∉ right → ∀ v ∈ right, v ∉ left → ¬ G.Adj u v

/-- `B` is a block of `G` inside `S`: a maximal irreducible subset of `S` with at least two
vertices. -/
def IsBlock (G : SimpleGraph V) (S B : Finset V) : Prop :=
  B ⊆ S ∧ 2 ≤ B.card ∧ Irreducible G B ∧
    ∀ T : Finset V, B ⊆ T → T ⊆ S → Irreducible G T → T = B

/-- The blocks of `G` inside `S`. -/
def blocks (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  @Finset.filter _ (IsBlock G S) (fun _ => Classical.propDecidable _) S.powerset

/-- The largest order of a block of `G`. -/
def largestBlockOrder [Fintype V] (G : SimpleGraph V) : ℕ :=
  (blocks G Finset.univ).sup Finset.card

/-- `G` restricted to `S` is a book with hubs `a`, `b`: every vertex of `S` is adjacent to
`a` and `b`, and the other vertices of `S` are pairwise non-adjacent. -/
def BookOn (G : SimpleGraph V) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ u ≠ v ∧ (u = a ∨ u = b ∨ v = a ∨ v = b)

/-- Every block of `G` is a book. -/
def BookBlocks [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ B ∈ blocks G Finset.univ, ∃ a b, BookOn G B a b

end Blocks

/-! ## Graph classes and named graphs -/

/-- Chordal graphs: every cycle of length at least four has a chord. -/
def IsChordal {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
    ∃ x y : V, x ∈ c.support ∧ y ∈ c.support ∧ G.Adj x y ∧ s(x, y) ∉ c.edges

/-- The gem: a path `1 - 2 - 3 - 4` and a vertex `0` adjacent to all of it. -/
def gem : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun a => .inr (.inl a))
    (fun b => b.elim .inl (fun c => .inr (.inr c.symm)))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel gem.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)))

/-- The house: the four-cycle `0 - 1 - 2 - 3` with the roof vertex `4` adjacent to `0` and `1`. -/
def house : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) ∈ ({s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(0, 4), s(1, 4)} :
    Finset (Sym2 (Fin 5)))
  symm := ⟨fun i j h => (Sym2.eq_swap : s(i, j) = s(j, i)) ▸ h⟩
  loopless := ⟨(of_decide_eq_true rfl : ∀ i : Fin 5, ¬ s(i, i) ∈ ({s(0, 1), s(0, 3), s(1, 2),
    s(2, 3), s(0, 4), s(1, 4)} : Finset (Sym2 (Fin 5))))⟩

instance : DecidableRel house.Adj := fun i j =>
  inferInstanceAs (Decidable (s(i, j) ∈ ({s(0, 1), s(0, 3), s(1, 2), s(2, 3), s(0, 4),
    s(1, 4)} : Finset (Sym2 (Fin 5)))))

/-- The four-cycle `C₄` on `Fin 4`: `i ~ j` iff `i + j` is odd (edges `01, 12, 23, 30`). -/
def square : SimpleGraph (Fin 4) where
  Adj i j := (i.val + j.val) % 2 = 1
  symm := ⟨fun i j h => (congrArg (· % 2) (Nat.add_comm j.val i.val)).trans h⟩
  loopless := ⟨(of_decide_eq_true rfl : ∀ i : Fin 4, ¬ (i.val + i.val) % 2 = 1)⟩

instance : DecidableRel square.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + j.val) % 2 = 1))

/-- `G` has no subgraph isomorphic to `K₄` (embeddings are induced). -/
def NoK4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ Nonempty ((⊤ : SimpleGraph (Fin 4)) ↪g G)

/-- `G` has no induced gem. -/
def NoGem {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ Nonempty (gem ↪g G)

/-- The book on the two hubs `inl false`, `inl true` with leaves `inr i`. -/
def bookGraph {ι : Type*} : SimpleGraph (Bool ⊕ ι) where
  Adj u v := match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := ⟨fun
    | .inl _, .inl _, h => Ne.symm h
    | .inl _, .inr _, _ => trivial
    | .inr _, .inl _, _ => trivial
    | .inr _, .inr _, h => h⟩
  loopless := ⟨fun
    | .inl _, h => h rfl
    | .inr _, h => h⟩

/-- The path with two edges `0 - 1`, `0 - 2`. -/
def path : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun a => a.2 a.1) (fun a => a.2 a.1)⟩

instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

/-- `G` is isomorphic to `K_{2,m}` for some `m ≥ 2`. -/
def HasWidthTwoModel {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (completeBipartiteGraph (Fin 2) (Fin m) ≃g G)

/-! ## Scalar functions -/

/-- `U(ρ, θ) = (1 - θ)^ρ`. -/
def c4U (ρ θ : ℝ) : ℝ := (1 - θ) ^ ρ
/-- `V(ρ, θ) = θ^ρ`. -/
def c4V (ρ θ : ℝ) : ℝ := θ ^ ρ
/-- The radicand `U² + 4UV - 4V²`. -/
def c4Radicand (ρ θ : ℝ) : ℝ := (c4U ρ θ) ^ 2 + 4 * c4U ρ θ * c4V ρ θ - 4 * (c4V ρ θ) ^ 2
/-- The ray denominator `U + 2V + √(U² + 4UV - 4V²)` of the four-cycle curve. -/
def rayDenom (ρ θ : ℝ) : ℝ := c4U ρ θ + 2 * c4V ρ θ + Real.sqrt (c4Radicand ρ θ)

/-- `P(λ) = 2λ⁴ + 9λ³ + 6λ² + 4λ - 8`. -/
def gemP (l : ℝ) : ℝ :=
  2 * l ^ 4 + 9 * l ^ 3 + 6 * l ^ 2 + 4 * l - 8

/-- `H(λ) = 2 + λ - λ² + 2λ³/(λ+2)²`. -/
def gemH (l : ℝ) : ℝ :=
  2 + l - l ^ 2 + 2 * l ^ 3 / (l + 2) ^ 2

/-! ## Chernoff bound -/

/-- The score `∑_{e ∈ M} c_e` of an outcome. -/
def score {E Ω : Type*} (states : Ω → Finset E) (c : E → ℝ) (ω : Ω) : ℝ :=
  ∑ e ∈ states ω, c e

/-- The mean `∑_e z_e c_e`. -/
def mean {E : Type*} [Fintype E] (z c : E → ℝ) : ℝ := ∑ e, z e * c e

/-- The probability that the score is at least `b`. -/
def tailMass {E Ω : Type*} [Fintype Ω] (states : Ω → Finset E) (w : Ω → ℝ) (c : E → ℝ)
    (b : ℝ) : ℝ :=
  ∑ ω, if b ≤ score states c ω then w ω else 0

end BlockAllocation
