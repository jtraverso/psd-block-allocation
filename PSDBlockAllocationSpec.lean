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
* `PolynomialTime f`: a Turing machine of Mathlib's model computes `f` on words in time
  polynomial in the input length; `encodeInstance`, `encodeSolution`, `encodeBook`,
  `encodeBookSolution`: the binary encodings of the optimizer and of the book oracle.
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

/-! ## Binary encodings and polynomial time

Words are lists of bits. `Turing.TM2ComputableInPolyTime` is Mathlib's notion: a machine with
finitely many stacks, finitely many labels and finitely many internal states, and a polynomial
`p` such that the machine halts on every input `x` with the stated output after at most
`p (length x)` steps. -/

/-- A function on words computed by one Turing machine of Mathlib's model in time polynomial in
the length of the input word. All stack alphabets of the machine are finite. -/
def PolynomialTime (f : List Bool → List Bool) : Prop :=
  ∃ c : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f,
    ∀ k : c.tm.K, Finite (c.tm.Γ k)

/-- A pair of words: every bit `b` of `x` is written `1 b`, then a `0`, then `y`. -/
def pairWord (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false] ++ y

/-- An integer: the sign bit followed by the binary digits of the absolute value (least
significant first). -/
def encodeInt (z : ℤ) : List Bool := decide (z < 0) :: z.natAbs.bits

/-- A rational number: its reduced numerator and its positive denominator, in binary. -/
def encodeRat (q : ℚ) : List Bool := pairWord (encodeInt q.num) q.den.bits

/-- A list of words: `1` followed by the pair of the first word and the remaining list; the empty
list is the empty word. -/
def encodeWords : List (List Bool) → List Bool
  | [] => []
  | x :: xs => true :: pairWord x (encodeWords xs)

/-- A rational vector, as the list of its entries. -/
def encodeVector {n : ℕ} (v : Fin n → ℚ) : List Bool :=
  encodeWords (List.ofFn fun i => encodeRat (v i))

/-- A rational square matrix, as the list of its rows. -/
def encodeMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  encodeWords (List.ofFn fun i => encodeVector (A i))

/-- The zero-one adjacency matrix. -/
def adjacencyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℚ :=
  fun u v => if G.Adj u v then 1 else 0

/-- The symmetric matrix of the edge weights, zero outside the edges. -/
def weightMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  fun u v => if h : G.Adj u v then w ⟨s(u, v), G.mem_edgeSet.mpr h⟩ else 0

/-- The input word of the optimizer: the graph and its rational edge weights. -/
def encodeInstance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) : List Bool :=
  pairWord (encodeMatrix (adjacencyMatrix G)) (encodeMatrix (weightMatrix G w))

/-- The output word of the optimizer: a rational value and a rational matrix. -/
def encodeSolution {n : ℕ} (value : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  pairWord (encodeRat value) (encodeMatrix Q)

/-- Every block of `G` is a book or a triangle-free graph. -/
def BookOrTriangleFreeBlocks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Prop :=
  ∀ B ∈ blocks G Finset.univ,
    (∃ a b, BookOn G B a b) ∨ (G.induce (B : Set V)).CliqueFree 3

/-! ## The book oracle -/

/-- The book objective `∑ a_i R_{xi}² + ∑ b_i R_{yi}² + c R_{xy}²`, with hubs `x = inl false`,
`y = inl true` and leaves `inr i`. -/
def bookObjective {m : ℕ} (a b : Fin m → ℝ) (c : ℝ)
    (R : Matrix (Bool ⊕ Fin m) (Bool ⊕ Fin m) ℝ) : ℝ :=
  (∑ i, a i * R (.inl false) (.inr i) ^ 2) + (∑ i, b i * R (.inl true) (.inr i) ^ 2) +
    c * R (.inl false) (.inl true) ^ 2

/-- The optimum `Φ_{B_m}(a, b, c)` over the supported correlations of the book with `m` leaves. -/
def bookOptimum {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) : ℝ :=
  sSup (bookObjective a b c '' {R | SupportedCorrelation (bookGraph (ι := Fin m)) R})

/-- `h(α, β, γ)`: the maximum of `α r + β s + γ t` over the `3 × 3` correlation matrices with
off-diagonal entries `r, s, t`. -/
def elliptopeSupport (α β γ : ℝ) : ℝ :=
  sSup {v | ∃ r s t : ℝ, (!![1, r, s; r, 1, t; s, t, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef ∧
    v = α * r + β * s + γ * t}

/-- The vector `a` followed by two zeros. -/
def padZero {m : ℕ} (a : Fin m → ℝ) : Fin (m + 2) → ℝ := Fin.append a (fun _ : Fin 2 => 0)

/-- The value of the coordinate pair `(i, j)` in formula (3.3). -/
def pairValue {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) (p : Fin (m + 2) × Fin (m + 2)) : ℝ :=
  (padZero a p.1 + padZero a p.2 + padZero b p.1 + padZero b p.2 + c +
    elliptopeSupport (padZero a p.1 - padZero a p.2) (padZero b p.1 - padZero b p.2) c) / 2

/-- The input word of the book oracle: the two vectors of hub-leaf weights and the hub weight. -/
def encodeBook {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) : List Bool :=
  pairWord (encodeVector a) (pairWord (encodeVector b) (encodeRat c))

/-- The output word of the book oracle: the value, the square of the hub-hub entry and the two
vectors of squares of the hub-leaf entries. -/
def encodeBookSolution {m : ℕ} (value zxy : ℚ) (zx zy : Fin m → ℚ) : List Bool :=
  pairWord (encodeRat value) (pairWord (encodeRat zxy)
    (pairWord (encodeVector zx) (encodeVector zy)))

/-! ## Compact rational laws -/

section Compact

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every block of `G` is a book, a pentagon, or `K_{2,m}` with `m ≥ 2`. -/
def CommonBlocks (G : SimpleGraph V) : Prop :=
  ∀ B ∈ blocks G Finset.univ, (∃ a b, BookOn G B a b) ∨
    Nonempty (SimpleGraph.cycleGraph 5 ≃g G.induce (B : Set V)) ∨
    HasWidthTwoModel (G.induce (B : Set V))

/-- The matchings of `G` with at most two edges. -/
def SmallMatching (G : SimpleGraph V) := {s : Finset G.edgeSet // IsMatching G s ∧ s.card ≤ 2}

instance (G : SimpleGraph V) [DecidableRel G.Adj] : Fintype (SmallMatching G) :=
  @Subtype.fintype _ (fun s => IsMatching G s ∧ s.card ≤ 2)
    (fun _ => Classical.propDecidable _) _

/-- The edges kept by the sampling rule: each vertex chooses a block or none (`χ`), each block
has a small matching (`σ`), and an edge of the matching of `B` is kept when both endpoints have
chosen `B`. -/
def keptEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → Option (blocks G Finset.univ)) (σ : blocks G Finset.univ → SmallMatching G) :
    Finset G.edgeSet :=
  @Finset.filter _ (fun e => ∃ B, χ (edgeLeft G e) = some B ∧ χ (edgeRight G e) = some B ∧
    e ∈ (σ B).val) (fun _ => Classical.propDecidable _) Finset.univ

/-- The product weight of the two tables `p` and `w`. -/
def tableWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → Option (blocks G Finset.univ) → ℚ) (w : blocks G Finset.univ → SmallMatching G → ℚ)
    (ω : (V → Option (blocks G Finset.univ)) × (blocks G Finset.univ → SmallMatching G)) : ℝ :=
  (((∏ v, p v (ω.1 v)) * ∏ B, w B (ω.2 B) : ℚ) : ℝ)

/-- The expected elementary symmetric polynomial of degree `k` of the numbers `a_e`, `e` in the
random edge set. -/
def homogeneousMoment {E Ω : Type*} [Fintype Ω] (states : Ω → Finset E) (weight : Ω → ℝ)
    (a : E → ℝ) (k : ℕ) : ℝ :=
  ∑ ω, weight ω * ∑ T ∈ (states ω).powersetCard k, ∏ e ∈ T, a e

end Compact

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
