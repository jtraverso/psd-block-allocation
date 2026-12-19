/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Block allocation for sparse semidefinite images: Challenge

Paper IV of the PSD series, *Block allocation for sparse semidefinite images: rational
optimization and Poisson matching laws*, Preprint 1.0.1 (doi:10.5281/zenodo.25058093).
The definitions are those of `PSDBlockAllocationSpec` (verbatim); the statements below are
proved in `PSDBlockAllocationSolution`. Everything is stated with Mathlib only.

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

/-! ## Statements

`G` is a finite simple graph on a finite type `V` (possibly empty). Exponents `r` are real. -/

section Statements

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Section 2: allocation, compactness and block locality -/

/-- Theorem 2.2 on a graph: vertex budgets `α v b ≥ 0` with `∑_b α v b ≤ 1` allocate
Poisson-admissible local vectors `z b` into the Poisson-admissible vector
`e ↦ ∑_b α_{left e, b} α_{right e, b} z_b(e)`. -/
theorem poissonAdmissible_allocate {B : Type*} [Fintype B] [DecidableEq B]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : V → B → ℝ)
    (hα : ∀ v b, 0 ≤ α v b) (hbudget : ∀ v, ∑ b, α v b ≤ 1)
    (z : B → G.edgeSet → ℝ) (hz : ∀ b, PoissonAdmissible G (z b)) :
    PoissonAdmissible G (fun e =>
      ∑ b, α (edgeLeft G e) b * α (edgeRight G e) b * z b e) := by
  sorry

/-- Lemma 2.5: the Poisson-admissible vectors form a compact set. -/
theorem isCompact_poissonAdmissible (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact {z | PoissonAdmissible G z} := by
  sorry

/-- Lemma 2.5: thinning, `0 ≤ y ≤ z` with `z` admissible gives `y` admissible. -/
theorem poissonAdmissible_downward (G : SimpleGraph V) [DecidableRel G.Adj]
    {z y : G.edgeSet → ℝ} (hz : PoissonAdmissible G z) (hy₀ : ∀ e, 0 ≤ y e)
    (hyz : ∀ e, y e ≤ z e) :
    PoissonAdmissible G y := by
  sorry

/-- Lemma 2.5: the retention factors of the powered image form the closed interval
`[0, κ_r(G)]` (the supremum is attained). -/
theorem retentionFactors_eq_Icc (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    retentionFactors G (poweredImage G r) = Set.Icc 0 (kappa G r) := by
  sorry

/-- Lemma 2.6: every PSD matrix supported on the edges of `G` is a nonnegative diagonal plus a
sum of PSD matrices, one supported on each block. -/
theorem exists_block_psd_decomposition (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (hG : GraphSupported G M) :
    ∃ (D : Matrix V V ℝ) (P : Finset V → Matrix V V ℝ),
      D.PosSemidef ∧ (∀ u v, u ≠ v → D u v = 0) ∧
      (∀ B, (P B).PosSemidef) ∧ (∀ B, RowSupported (P B) B) ∧
      (∀ B, GraphSupported G (P B)) ∧
      M = D + ∑ B ∈ blocks G Finset.univ, P B := by
  sorry

/-- Proposition 2.7: `G` is universally rational iff every block (as an induced subgraph) is. -/
theorem universallyRational_iff_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj] :
    UniversallyRational G ↔
      ∀ B ∈ blocks G Finset.univ, UniversallyRational (G.induce (B : Set V)) := by
  sorry

/-- Theorem 2.8: for exponents `r_B ≥ 2` and factors `t_B ∈ [0, 1]` on the blocks, the vector
`z_e = t_B |R_e|^{r_B}` (`B` the block of `e`) is Poisson-admissible for every supported
correlation matrix `R` exactly when `t_B ≤ κ_{r_B}(G[B])` for every block `B`. -/
theorem heterogeneous_retention_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (r t : Finset V → ℝ) (hr : ∀ B ∈ blocks G Finset.univ, 2 ≤ r B)
    (ht₀ : ∀ B ∈ blocks G Finset.univ, 0 ≤ t B) (ht₁ : ∀ B ∈ blocks G Finset.univ, t B ≤ 1) :
    (∀ R : Matrix V V ℝ, SupportedCorrelation G R → ∀ z : G.edgeSet → ℝ,
      (∀ B ∈ blocks G Finset.univ, ∀ e, edgeLeft G e ∈ B → edgeRight G e ∈ B →
        z e = t B * poweredEdge G R (r B) e) → PoissonAdmissible G z) ↔
      ∀ B ∈ blocks G Finset.univ, t B ≤ kappa (G.induce (B : Set V)) (r B) := by
  sorry

/-- Corollary 2.9: for `r ≥ 2` the retention constant is the minimum over the blocks. -/
theorem kappa_eq_min_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (hr : 2 ≤ r) (hne : (blocks G (Finset.univ : Finset V)).Nonempty) :
    kappa G r = (blocks G Finset.univ).inf' hne (fun B => kappa (G.induce (B : Set V)) r) := by
  sorry

/-- Corollary 2.9, empty case: without blocks (no edges) the constant is one. -/
theorem kappa_eq_one_of_no_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (h : blocks G (Finset.univ : Finset V) = ∅) : kappa G r = 1 := by
  sorry

/-- Example 2.4: the Poisson-admissible vectors of the four-cycle do not form a convex set. -/
theorem square_poissonAdmissible_not_convex :
    ¬ Convex ℝ {z : square.edgeSet → ℝ | PoissonAdmissible square z} := by
  sorry

/-! ### Section 3: rationality -/

open Matrix in
/-- Lemma 3.1 / Lemma C.1: the two-vector diagonal coupling problem over unit vectors has a
global maximizer `(u, v)` with joint support of size at most two. -/
theorem exists_two_coordinate_matrix_maximum {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (a b d : ι → ℝ) (c : ℝ) :
    ∃ u v : ι → ℝ,
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ ι)‖ = 1 ∧
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 1 ∧
      (Finset.univ.filter (fun i => u i ≠ 0 ∨ v i ≠ 0)).card ≤ 2 ∧
      ∀ x y : ι → ℝ,
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = 1 →
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ = 1 →
        x ⬝ᵥ (Matrix.diagonal a *ᵥ x) +
          (y ⬝ᵥ (Matrix.diagonal b *ᵥ y) + c * (x ⬝ᵥ (Matrix.diagonal d *ᵥ y)) ^ 2) ≤
        u ⬝ᵥ (Matrix.diagonal a *ᵥ u) +
          (v ⬝ᵥ (Matrix.diagonal b *ᵥ v) + c * (u ⬝ᵥ (Matrix.diagonal d *ᵥ v)) ^ 2) := by
  sorry

/-- Theorem 3.5: for a chordal graph, universal rationality, rational optimizers, book blocks,
and the absence of `K₄` and of the gem are equivalent. -/
theorem chordal_four_conditions {G : SimpleGraph V} [DecidableRel G.Adj] (hch : IsChordal G) :
    (UniversallyRational G ↔ RationalOptimizers G) ∧
    (UniversallyRational G ↔ BookBlocks G) ∧
    (UniversallyRational G ↔ NoK4 G ∧ NoGem G) := by
  sorry

/-- Theorem 3.5: a chordal graph whose blocks are not all books has a weight vector with
entries in `{-1, 0, 1}` and irrational optimum. -/
theorem ternary_irrational_of_not_bookBlocks {G : SimpleGraph V} [DecidableRel G.Adj]
    (hch : IsChordal G) (h : ¬ BookBlocks G) : TernaryIrrationalWitness G := by
  sorry

/-- Proposition 3.6: the house has integer weights in `{-1, 0, 1, 2}` with optimum
`20 - 12 √2`. -/
theorem house_integer_witness :
    ∃ w : house.edgeSet → ℚ, (∀ e, w e ∈ ({-1, 0, 1, 2} : Set ℚ)) ∧
      phi house (fun e => (w e : ℝ)) = 20 - 12 * Real.sqrt 2 := by
  sorry

/-- Proposition 3.6: the house is not universally rational. -/
theorem house_not_universallyRational : ¬ UniversallyRational house := by
  sorry

/-- Table 1: complete graphs `K_n` with `n ≥ 4` are not universally rational. -/
theorem complete_not_universallyRational {n : ℕ} (hn : 4 ≤ n) :
    ¬ UniversallyRational (⊤ : SimpleGraph (Fin n)) := by
  sorry

/-! ### Section 3: the book oracle and the polynomial-time optimizer -/

/-- Proposition 3.2, formula (3.3): for all real coefficients and every `m ≥ 0`, the optimum of
the book with `m` leaves is the largest of the values of the pairs `i < j` of the `m + 2`
coordinates, and there are `(m + 2).choose 2` such pairs. -/
theorem book_formula {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) :
    IsGreatest (pairValue a b c '' {p | p.1 < p.2}) (bookOptimum a b c) ∧
      (Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2)).card =
        (m + 2).choose 2 := by
  sorry

/-- Proposition 3.2, rational input: one polynomial-time Turing machine computes, from the
binary word of rational `a, b, c` with any number `m ≥ 0` of leaves, the optimum of the book and
the rational squared edge entries of an optimal supported correlation matrix. -/
theorem exists_polynomialTime_book_oracle :
    ∃ f : List Bool → List Bool, PolynomialTime f ∧
      ∀ (m : ℕ) (a b : Fin m → ℚ) (c : ℚ),
        ∃ (value zxy : ℚ) (zx zy : Fin m → ℚ),
          f (encodeBook a b c) = encodeBookSolution value zxy zx zy ∧
          bookOptimum (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c = (value : ℝ) ∧
          ∃ R : Matrix (Bool ⊕ Fin m) (Bool ⊕ Fin m) ℝ,
            SupportedCorrelation bookGraph R ∧
            R (.inl false) (.inl true) ^ 2 = (zxy : ℝ) ∧
            (∀ i, R (.inl false) (.inr i) ^ 2 = (zx i : ℝ)) ∧
            (∀ i, R (.inl true) (.inr i) ^ 2 = (zy i : ℝ)) ∧
            bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = (value : ℝ) := by
  sorry

/-- Theorem 3.4: one polynomial-time Turing machine takes the binary word of a graph `G` on
`Fin n` (any `n`) and of rational edge weights `w`. If every block of `G` is a book or
triangle-free, it returns the word of the rational optimum `φ_G(w)` and of the rational matrix of
the squared entries of a supported correlation matrix attaining it. Otherwise it returns the empty
word. -/
theorem exists_polynomialTime_block_optimizer :
    ∃ f : List Bool → List Bool, PolynomialTime f ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (w : G.edgeSet → ℚ),
        (BookOrTriangleFreeBlocks G →
          ∃ (value : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ),
            f (encodeInstance G w) = encodeSolution value Q ∧
            phi G (fun e => (w e : ℝ)) = (value : ℝ) ∧
            ∃ R : Matrix (Fin n) (Fin n) ℝ,
              SupportedCorrelation G R ∧ (∀ u v, R u v ^ 2 = (Q u v : ℝ)) ∧
              objective G (fun e => (w e : ℝ)) R = (value : ℝ)) ∧
        (¬ BookOrTriangleFreeBlocks G → f (encodeInstance G w) = []) := by
  sorry

/-- The output words of the optimizer are nonempty and determine the value and the matrix. -/
theorem encodeSolution_ne_nil_and_injective {n : ℕ} :
    (∀ (value : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ), encodeSolution value Q ≠ []) ∧
      Function.Injective (fun p : ℚ × Matrix (Fin n) (Fin n) ℚ => encodeSolution p.1 p.2) := by
  sorry

/-- The input word of the optimizer determines the number of vertices, the graph and the
weights. -/
theorem encodeInstance_injective {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (z : H.edgeSet → ℚ)
    (h : encodeInstance G w = encodeInstance H z) :
    ∃ hnm : n = m, (∀ u v, G.Adj u v ↔ H.Adj (Fin.cast hnm u) (Fin.cast hnm v)) ∧
      ∀ u v, weightMatrix G w u v = weightMatrix H z (Fin.cast hnm u) (Fin.cast hnm v) := by
  sorry

/-- The input word has length at most `12 (L + 6) n² + 6 n + 1` when the numerators and
denominators of the weights have at most `L ≥ 1` binary digits. -/
theorem length_encodeInstance_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (L : ℕ) (hL : 1 ≤ L)
    (hw : ∀ e, (w e).num.natAbs.size ≤ L ∧ (w e).den.size ≤ L) :
    (encodeInstance G w).length ≤ 12 * (L + 6) * n ^ 2 + 6 * n + 1 := by
  sorry

/-! ### Section 4: matching number two, books, the four-cycle, the pentagon, `K_{2,m}` -/

/-- Lemma 4.2: if `ν(G) ≤ 2`, the compatible-pair mass `∑_{e ∼ f} b_e b_f / 2` is at most
`(∑ b)² / 4` for `b ≥ 0`. -/
theorem graph_weighted_compatibility_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : matchingNumber G ≤ 2) (b : G.edgeSet → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (∑ e, ∑ f, if EdgeCompatible G e f then b e * b f else 0) / 2 ≤ (∑ e, b e) ^ 2 / 4 := by
  sorry

/-- Theorem 4.3: if `ν(G) ≤ 2`, a vector `z ≥ 0` is Poisson-admissible iff it has feasible pair
masses. -/
theorem graph_poisson_iff_pair_capacities (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : matchingNumber G ≤ 2) (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e) :
    PoissonAdmissible G z ↔ HasFeasiblePairMasses G z := by
  sorry

/-- Proposition 4.1: a book with at least one leaf has `κ_r = 1/3` for every `r ≥ 2`. -/
theorem kappa_book {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [DecidableRel (@bookGraph ι).Adj] (r : ℝ) (hr : 2 ≤ r) :
    kappa (@bookGraph ι) r = 1 / 3 := by
  sorry

/-- Proposition 4.1: the book without leaves (a single edge) has `κ_r = 1` for `r ≥ 0`. -/
theorem kappa_book_no_leaves {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    [DecidableRel (@bookGraph ι).Adj] (r : ℝ) (hr : 0 ≤ r) :
    kappa (@bookGraph ι) r = 1 := by
  sorry

/-- Theorem 4.6: the four-cycle has `κ_2 = 7/8`. -/
theorem kappa_square_two : kappa square 2 = 7 / 8 := by
  sorry

/-- Theorem 4.7: for `r ≥ 2`, `κ_r(C₄) = 2 / max_{θ ∈ [0, 1/2]} D_{r/2}(θ)`. -/
theorem kappa_square_eq_two_div_max (r : ℝ) (hr : 2 ≤ r) :
    kappa square r = 2 / sSup (rayDenom (r / 2) '' Set.Icc 0 (1 / 2)) := by
  sorry

/-- Proposition B.1: the least full-retention exponent `r₀` of the four-cycle exists and
`2.457914286470267 < r₀ < 2.457914286470268`. -/
theorem exists_enclosed_square_threshold :
    ∃ r₀, IsLeast (fullRetentionExponents square) r₀ ∧
      (2457914286470267 / 1000000000000000 : ℝ) < r₀ ∧
      r₀ < (614478571617567 / 250000000000000 : ℝ) := by
  sorry

/-- Proposition 4.8: the pentagon has full retention for every `r ≥ 2`. -/
theorem kappa_cycleGraph_five (r : ℝ) (hr : 2 ≤ r) :
    kappa (SimpleGraph.cycleGraph 5) r = 1 := by
  sorry

/-- Proposition 4.8: `K_{2,m}` with `m ≥ 2` has the retention curve of the four-cycle. -/
theorem kappa_completeBipartite_fin_two (I : Type*) [Fintype I] [DecidableEq I]
    [Nontrivial I] [DecidableRel (completeBipartiteGraph (Fin 2) I).Adj] (r : ℝ) (hr : 2 ≤ r) :
    kappa (completeBipartiteGraph (Fin 2) I) r = kappa (SimpleGraph.cycleGraph 4) r := by
  sorry

open Classical in
/-- Corollary 4.9: if every block is triangle-free with matching number at most two, then
`κ_r(G)` is `κ_r(C₄)` when some block is a `K_{2,m}` (`m ≥ 2`) and `1` otherwise. -/
theorem kappa_blocks_matching_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : ∀ B ∈ blocks G Finset.univ, (G.induce (B : Set V)).CliqueFree 3)
    (hnu : ∀ B ∈ blocks G Finset.univ, matchingNumber (G.induce (B : Set V)) ≤ 2)
    (r : ℝ) (hr : 2 ≤ r) :
    kappa G r =
      if ∃ B ∈ blocks G Finset.univ, HasWidthTwoModel (G.induce (B : Set V))
      then kappa (SimpleGraph.cycleGraph 4) r else 1 := by
  sorry

/-- Corollary 4.10: under a finite Poisson law with marginals `z`, the score
`∑_{e ∈ M} c_e` with `0 ≤ c ≤ 1` and mean `μ` satisfies
`P(score ≥ (1 + δ) μ) ≤ (e^δ / (1 + δ)^(1 + δ))^μ` for `δ ≥ 0`. -/
theorem upper_tail_chernoff {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z c : E → ℝ) (w : Ω → ℝ) (hw : IsPoissonWeight states z w)
    (hc₀ : ∀ e, 0 ≤ c e) (hc₁ : ∀ e, c e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    tailMass states w c ((1 + δ) * mean z c) ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ mean z c := by
  sorry

/-! ### Section 5: thresholds and cliques -/

/-- Proposition 5.1: the full-retention threshold is finite iff `G` is triangle-free. -/
theorem threshold_finite_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    fullRetentionThreshold G < ⊤ ↔ G.CliqueFree 3 := by
  sorry

/-- Proposition 5.1: for triangle-free `G` the threshold is the maximum of `2` and the block
thresholds. -/
theorem threshold_eq_max_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    fullRetentionThreshold G =
      max 2 ((blocks G Finset.univ).sup
        (fun B => fullRetentionThreshold (G.induce (B : Set V)))) := by
  sorry

/-- Proposition 5.2: every triangle-free graph has `κ_r ≥ 1/2` for `r ≥ 2`. -/
theorem half_le_kappa_triangleFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (r : ℝ) (hr : 2 ≤ r) : 1 / 2 ≤ kappa G r := by
  sorry

/-- Corollary 5.4: odd cliques, `κ_r(K_{2s-1}) = 1/(2s - 1)` for `s ≥ 2` and `r ≥ 0`. -/
theorem kappa_odd_clique (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin (2 * s - 1))) r = 1 / (2 * (s : ℝ) - 1) := by
  sorry

/-- Corollary 5.4: `κ_r(K₄) = (3 - √3)/6` for `r ≥ 0`. -/
theorem kappa_K4 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 4)) r = (3 - Real.sqrt 3) / 6 := by
  sorry

/-- Corollary 5.4: `κ_r(K₅) = 1/5` for `r ≥ 0`. -/
theorem kappa_K5 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 5)) r = 1 / 5 := by
  sorry

/-- Corollary 5.4: for `n ≥ 2`, `κ_r(K_n)` is transcendental iff `n` is even and `n ≥ 6`. -/
theorem kappa_clique_transcendental_iff (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    Transcendental ℚ (kappa (⊤ : SimpleGraph (Fin n)) r) ↔ 6 ≤ n ∧ Even n := by
  sorry

/-- Corollary 5.5: if every block is a clique and `G` has an edge, `κ_r(G)` (`r ≥ 2`) is the
constant of the largest block clique. -/
theorem kappa_eq_largest_clique (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∃ u v, G.Adj u v) (hclique : ∀ B ∈ blocks G Finset.univ, G.IsClique (B : Set V))
    (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = kappa (⊤ : SimpleGraph (Fin (largestBlockOrder G))) r := by
  sorry

/-- The hypothesis `r ≥ 2` in Corollary 2.9 is needed: the path with two edges has `κ_r < 1`
for `0 < r < 2`. -/
theorem path_kappa_lt_one (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) : kappa path r < 1 := by
  sorry

/-! ### Section 5: compact rational laws -/

/-- Corollary 5.3 at `r = 2` and the compact rational description after it: if every block of `G`
is a book, a pentagon or `K_{2,m}` with `m ≥ 2` and `Q` is a supported correlation matrix with
rational entries, then there are rational tables `p` (the category of each vertex) and `w` (a law
on matchings with at most two edges for each block, supported on the edges of the block) whose
product law on kept edges has the marginals `κ_2(G[B]) Q_e²` (`B` the block of `e`), the Poisson
product bound, and every homogeneous bound. -/
theorem exists_compact_rational_law (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : CommonBlocks G) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (fun u v => (Q u v : ℝ))) :
    ∃ (p : V → Option (blocks G Finset.univ) → ℚ)
      (w : blocks G Finset.univ → SmallMatching G → ℚ) (z : G.edgeSet → ℚ),
      (∀ v c, 0 ≤ p v c) ∧ (∀ v, ∑ c, p v c = 1) ∧
      (∀ B s, 0 ≤ w B s) ∧ (∀ B, ∑ s, w B s = 1) ∧
      (∀ B s, w B s ≠ 0 → ∀ e ∈ s.val, edgeLeft G e ∈ B.val ∧ edgeRight G e ∈ B.val) ∧
      (∀ e, ∃ B ∈ blocks G Finset.univ, edgeLeft G e ∈ B ∧ edgeRight G e ∈ B ∧
        (z e : ℝ) = kappa (G.induce (B : Set V)) 2 * (Q (edgeLeft G e) (edgeRight G e) : ℝ) ^ 2) ∧
      IsPoissonWeight (fun ω => keptEdges G ω.1 ω.2) (fun e => (z e : ℝ)) (tableWeight G p w) ∧
      ∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneousMoment (fun ω => keptEdges G ω.1 ω.2) (tableWeight G p w) a k ≤
          (∑ e, (z e : ℝ) * a e) ^ k / (k.factorial : ℝ) := by
  sorry

/-- Size of the two tables: at most one block per edge, and at most `(|E| + 1)²` matchings with
at most two edges. -/
theorem compact_table_size (G : SimpleGraph V) [DecidableRel G.Adj] :
    (blocks G (Finset.univ : Finset V)).card ≤ Fintype.card G.edgeSet ∧
      Fintype.card (SmallMatching G) ≤ (Fintype.card G.edgeSet + 1) ^ 2 := by
  sorry

/-! ### Appendix A: the gem -/

/-- Proposition A.1: some weights in `{-1, 0, 1}` on the gem have optimum `H(λ)` at every
nonnegative root `λ` of `P`. -/
theorem gem_ternary_witness :
    ∃ w : gem.edgeSet → ℚ, (∀ e, w e ∈ ({-1, 0, 1} : Set ℚ)) ∧
      ∀ l : ℝ, 0 ≤ l → gemP l = 0 → phi gem (fun e => (w e : ℝ)) = gemH l := by
  sorry

/-- Proposition A.1: the gem is not universally rational. -/
theorem gem_not_universallyRational : ¬ UniversallyRational gem := by
  sorry

/-- Corollary A.2: `P` has exactly one nonnegative root. -/
theorem gemP_existsUnique_nonneg_root : ∃! l : ℝ, 0 ≤ l ∧ gemP l = 0 := by
  sorry

/-- Corollary A.2: `H(λ)` is irrational at the nonnegative root of `P`. -/
theorem gemH_irrational_of_nonneg_root (l : ℝ) (hl : 0 ≤ l) (hP : gemP l = 0) :
    Irrational (gemH l) := by
  sorry

end Statements

end BlockAllocation
