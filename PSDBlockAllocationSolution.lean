/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocationSpec
public import PSDBlockAllocation.UnifiedPSD.PoissonRankTwo
public import PSDBlockAllocation.GraphPairCapacity
public import PSDBlockAllocation.GraphRetention
public import PSDBlockAllocation.GraphPoweredRetention
public import PSDBlockAllocation.GraphFullThreshold
public import PSDBlockAllocation.FiniteBlockDecomposition
public import PSDBlockAllocation.GraphCliqueBlocks
public import PSDBlockAllocation.GraphChordalRationality
public import PSDBlockAllocation.BookStructure
public import PSDBlockAllocation.GeneralPairCapacity
public import PSDBlockAllocation.C4Curve
public import PSDBlockAllocation.GraphPoissonAllocation
public import PSDBlockAllocation.GraphPoissonTopology
public import PSDBlockAllocation.GraphPoissonThinning
public import PSDBlockAllocation.GraphBlockExtraction
public import PSDBlockAllocation.GraphRationalityInduced
public import PSDBlockAllocation.GraphLocalityTheorems
public import PSDBlockAllocation.GraphBlockLocality
public import PSDBlockAllocation.GraphC4Nonconvex
public import PSDBlockAllocation.DiagonalCouplingMaximum
public import PSDBlockAllocation.GraphHouse
public import PSDBlockAllocation.TableOneConsequences
public import PSDBlockAllocation.GraphBookRetention
public import PSDBlockAllocation.GraphC4
public import PSDBlockAllocation.C4PoweredCurve
public import PSDBlockAllocation.C4ThresholdEnclosure
public import PSDBlockAllocation.GraphPentagon
public import PSDBlockAllocation.GraphK2m
public import PSDBlockAllocation.RankTwoBlockRetention
public import PSDBlockAllocation.PoissonChernoff
public import PSDBlockAllocation.GraphThresholdLocality
public import PSDBlockAllocation.LocalMinimumRetention
public import PSDBlockAllocation.GraphOddClique
public import PSDBlockAllocation.GraphSmallCliques
public import PSDBlockAllocation.GraphCliqueArithmetic
public import PSDBlockAllocation.GraphSubquadraticObstruction
public import PSDBlockAllocation.GraphGemRationality
public import PSDBlockAllocation.GemPositiveRoot

/-!
# Block allocation for sparse semidefinite images: Solution

Proofs of the statements of `PSDBlockAllocationChallenge`. The definitions come from
`PSDBlockAllocationSpec` (identical to those of the Challenge); the proofs are thin wrappers over
the library `PSDBlockAllocation` (namespace `UnifiedPSD`), the Lean source of the Paper IV
release 1.0.1 ported to the module system, whose definitions have the same bodies (bridged in
`BlockAllocation.Bridge`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace BlockAllocation

/-! ## Bridges between the definitions of `PSDBlockAllocationSpec` and the library

Each definition of the Spec has the same body as the corresponding library definition
(namespace `UnifiedPSD`); the structures of the library (`FinitePoissonLaw`, `Separation`,
`BookOn`, `FeasiblePairMasses`) correspond to the Spec propositions field by field. -/

namespace Bridge

open UnifiedPSD

theorem hasPoissonLaw_iff {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z : E → ℝ) :
    HasPoissonLaw states z ↔ Nonempty (PoissonRankTwo.FinitePoissonLaw states z) := by
  constructor
  · rintro ⟨w, h0, h1, h2, h3⟩
    exact ⟨⟨w, h0, h1, h2, h3⟩⟩
  · rintro ⟨L⟩
    exact ⟨L.weight, L.nonneg, L.normalized, L.marginal, L.poisson⟩

/-- `HasPoissonLaw` is invariant under a relabelling of the outcomes. -/
theorem hasPoissonLaw_equiv {E Ω Ω' : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    [Fintype Ω'] (σ : Ω ≃ Ω') (states : Ω' → Finset E) (z : E → ℝ) :
    HasPoissonLaw (fun ω => states (σ ω)) z ↔ HasPoissonLaw states z := by
  constructor
  · rintro ⟨w, h0, h1, h2, h3⟩
    refine ⟨fun ω' => w (σ.symm ω'), fun _ => h0 _, ?_, ?_, ?_⟩
    · rw [← h1]
      exact Fintype.sum_equiv σ.symm _ _ (fun _ => rfl)
    · intro e
      rw [← h2 e]
      exact Fintype.sum_equiv σ.symm _ _ (fun ω' => by simp)
    · intro a ha
      refine le_trans (le_of_eq ?_) (h3 a ha)
      exact Fintype.sum_equiv σ.symm _ _ (fun ω' => by simp)
  · rintro ⟨w, h0, h1, h2, h3⟩
    refine ⟨fun ω => w (σ ω), fun _ => h0 _, ?_, ?_, ?_⟩
    · rw [← h1]
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
    · intro e
      rw [← h2 e]
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
    · intro a ha
      refine le_trans (le_of_eq ?_) (h3 a ha)
      exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem poissonAdmissible_iff (G : SimpleGraph V) [DecidableRel G.Adj] (z : G.edgeSet → ℝ) :
    PoissonAdmissible G z ↔ GraphPairCapacity.PoissonAdmissible G z := by
  let σ : MatchingState G ≃ GraphPairCapacity.MatchingState G :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  unfold PoissonAdmissible GraphPairCapacity.PoissonAdmissible
  rw [← hasPoissonLaw_iff]
  exact hasPoissonLaw_equiv σ (fun s : GraphPairCapacity.MatchingState G => s.val) z

theorem matchingNumber_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingNumber G = GraphPairCapacity.matchingNumber G := rfl

theorem retentionFactors_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (Q : Set (G.edgeSet → ℝ)) :
    retentionFactors G Q = GraphRetention.retentionFactors G Q := by
  ext t
  simp only [retentionFactors, GraphRetention.retentionFactors, Set.mem_ofPred_eq,
    poissonAdmissible_iff]

theorem poweredImage_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    poweredImage G r = GraphPoweredRetention.poweredImage G r := rfl

theorem kappa_eq (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    kappa G r = GraphPoweredRetention.kappa G r := by
  unfold kappa GraphPoweredRetention.kappa GraphRetention.retentionConstant
  rw [retentionFactors_eq, poweredImage_eq]

theorem fullRetentionExponents_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    fullRetentionExponents G = GraphPoweredRetention.fullRetentionExponents G := by
  ext r
  simp only [fullRetentionExponents, GraphPoweredRetention.fullRetentionExponents,
    Set.mem_ofPred_eq, kappa_eq]

theorem fullRetentionThreshold_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    fullRetentionThreshold G = GraphFullThreshold.fullRetentionThreshold G := by
  unfold fullRetentionThreshold GraphFullThreshold.fullRetentionThreshold
  rw [fullRetentionExponents_eq]

theorem irreducible_iff {W : Type*} [DecidableEq W] (G : SimpleGraph W) (S : Finset W) :
    Irreducible G S ↔ FiniteBlockDecomposition.Irreducible G S := by
  unfold Irreducible FiniteBlockDecomposition.Irreducible
  constructor
  · rintro h ⟨c⟩
    exact h ⟨c.left, c.right, c.left_strict, c.right_strict, c.union_eq, c.inter_small,
      c.no_cross⟩
  · rintro h ⟨l, r, h1, h2, h3, h4, h5⟩
    exact h ⟨⟨l, r, h1, h2, h3, h4, h5⟩⟩

theorem isBlock_iff {W : Type*} [DecidableEq W] (G : SimpleGraph W) (S B : Finset W) :
    IsBlock G S B ↔ FiniteBlockDecomposition.IsBlock G S B := by
  simp only [IsBlock, FiniteBlockDecomposition.IsBlock, irreducible_iff]

theorem blocks_eq {W : Type*} [DecidableEq W] (G : SimpleGraph W) (S : Finset W) :
    blocks G S = FiniteBlockDecomposition.blocks G S := by
  ext B
  have h : B ∈ blocks G S ↔ B ∈ S.powerset ∧ IsBlock G S B :=
    @Finset.mem_filter _ (IsBlock G S) (fun _ => Classical.propDecidable _) S.powerset B
  rw [h, FiniteBlockDecomposition.mem_blocks_iff, ← isBlock_iff, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem largestBlockOrder_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    largestBlockOrder G = GraphCliqueBlocks.largestBlockOrder G := by
  unfold largestBlockOrder GraphCliqueBlocks.largestBlockOrder
  rw [blocks_eq]

theorem bookBlocks_iff (G : SimpleGraph V) :
    BookBlocks G ↔ GraphChordalRationality.BookBlocks G := by
  have hbook (S : Finset V) (a b : V) :
      BookOn G S a b ↔ ChordalBookStructure.BookOn G S a b :=
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩
  simp only [BookBlocks, GraphChordalRationality.BookBlocks, blocks_eq, hbook]

theorem hasFeasiblePairMasses_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : G.edgeSet → ℝ) :
    HasFeasiblePairMasses G z ↔
      Nonempty (GeneralPairCapacity.FeasiblePairMasses (GraphPairCapacity.EdgeCompatible G) z) := by
  constructor
  · rintro ⟨q, h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨q, h1, h2, h3, h4, h5, h6⟩⟩
  · rintro ⟨F⟩
    exact ⟨F.q, F.symmetric, F.supported, F.nonneg, F.cap, F.incidence, F.total⟩

theorem rayDenom_eq : rayDenom = C4Curve.rayDenom := rfl

end Bridge

open UnifiedPSD Bridge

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
  exact (poissonAdmissible_iff G _).2
    (GraphPoissonAllocation.poissonAdmissible_allocate G α hα hbudget z
      (fun b => (poissonAdmissible_iff G _).1 (hz b)))

/-- Lemma 2.5: the Poisson-admissible vectors form a compact set. -/
theorem isCompact_poissonAdmissible (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCompact {z | PoissonAdmissible G z} := by
  have h : {z | PoissonAdmissible G z} = {z | GraphPairCapacity.PoissonAdmissible G z} := by
    ext z
    exact poissonAdmissible_iff G z
  rw [h]
  exact GraphPoissonTopology.isCompact_poissonAdmissible G

/-- Lemma 2.5: thinning, `0 ≤ y ≤ z` with `z` admissible gives `y` admissible. -/
theorem poissonAdmissible_downward (G : SimpleGraph V) [DecidableRel G.Adj]
    {z y : G.edgeSet → ℝ} (hz : PoissonAdmissible G z) (hy₀ : ∀ e, 0 ≤ y e)
    (hyz : ∀ e, y e ≤ z e) :
    PoissonAdmissible G y := by
  rw [poissonAdmissible_iff] at hz ⊢
  exact GraphPoissonThinning.poissonAdmissible_downward (G := G) hz hy₀ hyz

/-- Lemma 2.5: the retention factors of the powered image form the closed interval
`[0, κ_r(G)]` (the supremum is attained). -/
theorem retentionFactors_eq_Icc (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    retentionFactors G (poweredImage G r) = Set.Icc 0 (kappa G r) := by
  rw [retentionFactors_eq, poweredImage_eq, kappa_eq]
  exact GraphPoweredRetention.powered_retentionFactors_eq_Icc G r

/-- Lemma 2.6: every PSD matrix supported on the edges of `G` is a nonnegative diagonal plus a
sum of PSD matrices, one supported on each block. -/
theorem exists_block_psd_decomposition (G : SimpleGraph V) (M : Matrix V V ℝ)
    (hM : M.PosSemidef) (hG : GraphSupported G M) :
    ∃ (D : Matrix V V ℝ) (P : Finset V → Matrix V V ℝ),
      D.PosSemidef ∧ (∀ u v, u ≠ v → D u v = 0) ∧
      (∀ B, (P B).PosSemidef) ∧ (∀ B, RowSupported (P B) B) ∧
      (∀ B, GraphSupported G (P B)) ∧
      M = D + ∑ B ∈ blocks G Finset.univ, P B := by
  obtain ⟨D, P, h1, h2, h3, h4, h5, h6⟩ :=
    GraphBlockExtraction.exists_block_psd_decomposition G M hM hG
  exact ⟨D, P, h1, h2, h3, h4, h5, by rw [blocks_eq]; exact h6⟩

/-- Proposition 2.7: `G` is universally rational iff every block (as an induced subgraph) is. -/
theorem universallyRational_iff_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj] :
    UniversallyRational G ↔
      ∀ B ∈ blocks G Finset.univ, UniversallyRational (G.induce (B : Set V)) := by
  rw [blocks_eq]
  exact GraphRationalityInduced.universallyRational_iff_induced_blocks G

/-- Corollary 2.9: for `r ≥ 2` the retention constant is the minimum over the blocks. -/
theorem kappa_eq_min_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (hr : 2 ≤ r) (hne : (blocks G (Finset.univ : Finset V)).Nonempty) :
    kappa G r = (blocks G Finset.univ).inf' hne (fun B => kappa (G.induce (B : Set V)) r) := by
  have hne' : (FiniteBlockDecomposition.blocks G (Finset.univ : Finset V)).Nonempty := by
    rw [← blocks_eq]
    exact hne
  rw [kappa_eq, GraphLocalityTheorems.kappa_eq_min_induced_blocks G r hr hne']
  exact Finset.inf'_congr hne' (blocks_eq G _).symm (fun B _ => (kappa_eq _ r).symm)

/-- Corollary 2.9, empty case: without blocks (no edges) the constant is one. -/
theorem kappa_eq_one_of_no_blocks (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ)
    (h : blocks G (Finset.univ : Finset V) = ∅) : kappa G r = 1 := by
  rw [kappa_eq]
  exact GraphBlockLocality.kappa_eq_one_of_no_blocks G r (by rw [← blocks_eq]; exact h)

/-- Example 2.4: the Poisson-admissible vectors of the four-cycle do not form a convex set. -/
theorem square_poissonAdmissible_not_convex :
    ¬ Convex ℝ {z : square.edgeSet → ℝ | PoissonAdmissible square z} := by
  have h : {z : square.edgeSet → ℝ | PoissonAdmissible square z} =
      {z | GraphPairCapacity.PoissonAdmissible GraphC4.square z} := by
    ext z
    exact poissonAdmissible_iff square z
  rw [h]
  exact GraphC4Nonconvex.poissonAdmissible_not_convex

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
  exact DiagonalCouplingMaximum.exists_two_coordinate_matrix_maximum a b d c

/-- Theorem 3.5: for a chordal graph, universal rationality, rational optimizers, book blocks,
and the absence of `K₄` and of the gem are equivalent. -/
theorem chordal_four_conditions {G : SimpleGraph V} [DecidableRel G.Adj] (hch : IsChordal G) :
    (UniversallyRational G ↔ RationalOptimizers G) ∧
    (UniversallyRational G ↔ BookBlocks G) ∧
    (UniversallyRational G ↔ NoK4 G ∧ NoGem G) := by
  obtain ⟨h1, h2, h3⟩ := GraphChordalRationality.chordal_four_conditions (G := G) hch
  exact ⟨h1, h2.trans (bookBlocks_iff G).symm, h3⟩

/-- Theorem 3.5: a chordal graph whose blocks are not all books has a weight vector with
entries in `{-1, 0, 1}` and irrational optimum. -/
theorem ternary_irrational_of_not_bookBlocks {G : SimpleGraph V} [DecidableRel G.Adj]
    (hch : IsChordal G) (h : ¬ BookBlocks G) : TernaryIrrationalWitness G := by
  exact GraphChordalRationality.ternary_irrational_of_not_bookBlocks hch
    (fun h' => h ((bookBlocks_iff G).2 h'))

/-- Proposition 3.6: the house has integer weights in `{-1, 0, 1, 2}` with optimum
`20 - 12 √2`. -/
theorem house_integer_witness :
    ∃ w : house.edgeSet → ℚ, (∀ e, w e ∈ ({-1, 0, 1, 2} : Set ℚ)) ∧
      phi house (fun e => (w e : ℝ)) = 20 - 12 * Real.sqrt 2 := by
  refine ⟨fun e => GraphHouse.weight e, ?_, GraphHouse.phi_integer_witness⟩
  intro e
  obtain ⟨i, rfl⟩ := GraphHouse.edgeEquiv.surjective e
  simp only [GraphHouse.weight, Equiv.symm_apply_apply]
  fin_cases i <;> simp [GraphHouse.weightVector]

/-- Proposition 3.6: the house is not universally rational. -/
theorem house_not_universallyRational : ¬ UniversallyRational house := by
  exact GraphHouse.not_universallyRational

/-- Table 1: complete graphs `K_n` with `n ≥ 4` are not universally rational. -/
theorem complete_not_universallyRational {n : ℕ} (hn : 4 ≤ n) :
    ¬ UniversallyRational (⊤ : SimpleGraph (Fin n)) := by
  exact TableOneConsequences.complete_not_universallyRational hn

/-! ### Section 4: matching number two, books, the four-cycle, the pentagon, `K_{2,m}` -/

/-- Lemma 4.2: if `ν(G) ≤ 2`, the compatible-pair mass `∑_{e ∼ f} b_e b_f / 2` is at most
`(∑ b)² / 4` for `b ≥ 0`. -/
theorem graph_weighted_compatibility_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : matchingNumber G ≤ 2) (b : G.edgeSet → ℝ) (hb : ∀ e, 0 ≤ b e) :
    (∑ e, ∑ f, if EdgeCompatible G e f then b e * b f else 0) / 2 ≤ (∑ e, b e) ^ 2 / 4 := by
  exact GraphPairCapacity.graph_weighted_compatibility_bound G
    (by rw [← matchingNumber_eq]; exact hnu) b hb

/-- Theorem 4.3: if `ν(G) ≤ 2`, a vector `z ≥ 0` is Poisson-admissible iff it has feasible pair
masses. -/
theorem graph_poisson_iff_pair_capacities (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : matchingNumber G ≤ 2) (z : G.edgeSet → ℝ) (hz : ∀ e, 0 ≤ z e) :
    PoissonAdmissible G z ↔ HasFeasiblePairMasses G z := by
  rw [poissonAdmissible_iff, hasFeasiblePairMasses_iff]
  exact GraphPairCapacity.graph_poisson_iff_pair_capacities G
    (by rw [← matchingNumber_eq]; exact hnu) z hz

/-- Proposition 4.1: a book with at least one leaf has `κ_r = 1/3` for every `r ≥ 2`. -/
theorem kappa_book {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [DecidableRel (@bookGraph ι).Adj] (r : ℝ) (hr : 2 ≤ r) :
    kappa (@bookGraph ι) r = 1 / 3 := by
  rw [kappa_eq]
  convert GraphBookRetention.kappa_book (ι := ι) r hr using 2
  rfl

/-- Proposition 4.1: the book without leaves (a single edge) has `κ_r = 1` for `r ≥ 0`. -/
theorem kappa_book_no_leaves {ι : Type*} [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    [DecidableRel (@bookGraph ι).Adj] (r : ℝ) (hr : 0 ≤ r) :
    kappa (@bookGraph ι) r = 1 := by
  rw [kappa_eq]
  convert GraphBookRetention.kappa_book_no_leaves (ι := ι) r hr using 2
  rfl

/-- Theorem 4.6: the four-cycle has `κ_2 = 7/8`. -/
theorem kappa_square_two : kappa square 2 = 7 / 8 := by
  rw [kappa_eq]
  exact GraphC4.kappa_square_two

/-- Theorem 4.7: for `r ≥ 2`, `κ_r(C₄) = 2 / max_{θ ∈ [0, 1/2]} D_{r/2}(θ)`. -/
theorem kappa_square_eq_two_div_max (r : ℝ) (hr : 2 ≤ r) :
    kappa square r = 2 / sSup (rayDenom (r / 2) '' Set.Icc 0 (1 / 2)) := by
  rw [kappa_eq, rayDenom_eq]
  exact C4PoweredCurve.kappa_square_eq_two_div_max r hr

/-- Proposition B.1: the least full-retention exponent `r₀` of the four-cycle exists and
`2.457914286470267 < r₀ < 2.457914286470268`. -/
theorem exists_enclosed_square_threshold :
    ∃ r₀, IsLeast (fullRetentionExponents square) r₀ ∧
      (2457914286470267 / 1000000000000000 : ℝ) < r₀ ∧
      r₀ < (614478571617567 / 250000000000000 : ℝ) := by
  rw [fullRetentionExponents_eq]
  exact C4ThresholdEnclosure.exists_enclosed_square_threshold

/-- Proposition 4.8: the pentagon has full retention for every `r ≥ 2`. -/
theorem kappa_cycleGraph_five (r : ℝ) (hr : 2 ≤ r) :
    kappa (SimpleGraph.cycleGraph 5) r = 1 := by
  rw [kappa_eq]
  exact GraphPentagon.kappa_cycleGraph_five r hr

/-- Proposition 4.8: `K_{2,m}` with `m ≥ 2` has the retention curve of the four-cycle. -/
theorem kappa_completeBipartite_fin_two (I : Type*) [Fintype I] [DecidableEq I]
    [Nontrivial I] [DecidableRel (completeBipartiteGraph (Fin 2) I).Adj] (r : ℝ) (hr : 2 ≤ r) :
    kappa (completeBipartiteGraph (Fin 2) I) r = kappa (SimpleGraph.cycleGraph 4) r := by
  rw [kappa_eq, kappa_eq]
  convert GraphK2m.kappa_completeBipartite_fin_two I r hr using 2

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
  rw [kappa_eq, kappa_eq, blocks_eq]
  exact RankTwoBlockRetention.kappa_blocks_matching_two G
    (fun B hB => htri B (by rw [blocks_eq]; exact hB))
    (fun B hB => by rw [← matchingNumber_eq]; exact hnu B (by rw [blocks_eq]; exact hB)) r hr

/-- Corollary 4.10: under a finite Poisson law with marginals `z`, the score
`∑_{e ∈ M} c_e` with `0 ≤ c ≤ 1` and mean `μ` satisfies
`P(score ≥ (1 + δ) μ) ≤ (e^δ / (1 + δ)^(1 + δ))^μ` for `δ ≥ 0`. -/
theorem upper_tail_chernoff {E Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Ω]
    (states : Ω → Finset E) (z c : E → ℝ) (w : Ω → ℝ) (hw : IsPoissonWeight states z w)
    (hc₀ : ∀ e, 0 ≤ c e) (hc₁ : ∀ e, c e ≤ 1) (δ : ℝ) (hδ : 0 ≤ δ) :
    tailMass states w c ((1 + δ) * mean z c) ≤
      (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ mean z c := by
  exact PoissonChernoff.upper_tail_chernoff states z c
    ⟨w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩ hc₀ hc₁ δ hδ

/-! ### Section 5: thresholds and cliques -/

/-- Proposition 5.1: the full-retention threshold is finite iff `G` is triangle-free. -/
theorem threshold_finite_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    fullRetentionThreshold G < ⊤ ↔ G.CliqueFree 3 := by
  rw [fullRetentionThreshold_eq]
  exact GraphFullThreshold.threshold_finite_iff G

/-- Proposition 5.1: for triangle-free `G` the threshold is the maximum of `2` and the block
thresholds. -/
theorem threshold_eq_max_induced_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    fullRetentionThreshold G =
      max 2 ((blocks G Finset.univ).sup
        (fun B => fullRetentionThreshold (G.induce (B : Set V)))) := by
  rw [fullRetentionThreshold_eq, blocks_eq]
  simp only [fullRetentionThreshold_eq]
  exact GraphThresholdLocality.threshold_eq_max_induced_blocks G hG

/-- Proposition 5.2: every triangle-free graph has `κ_r ≥ 1/2` for `r ≥ 2`. -/
theorem half_le_kappa_triangleFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (r : ℝ) (hr : 2 ≤ r) : 1 / 2 ≤ kappa G r := by
  rw [kappa_eq]
  exact LocalMinimumRetention.half_le_kappa_triangleFree G hG r hr

/-- Corollary 5.4: odd cliques, `κ_r(K_{2s-1}) = 1/(2s - 1)` for `s ≥ 2` and `r ≥ 0`. -/
theorem kappa_odd_clique (s : ℕ) (hs : 2 ≤ s) (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin (2 * s - 1))) r = 1 / (2 * (s : ℝ) - 1) := by
  rw [kappa_eq]
  exact GraphOddClique.kappa_odd s hs r hr

/-- Corollary 5.4: `κ_r(K₄) = (3 - √3)/6` for `r ≥ 0`. -/
theorem kappa_K4 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 4)) r = (3 - Real.sqrt 3) / 6 := by
  rw [kappa_eq]
  exact GraphSmallCliques.kappa_K4 r hr

/-- Corollary 5.4: `κ_r(K₅) = 1/5` for `r ≥ 0`. -/
theorem kappa_K5 (r : ℝ) (hr : 0 ≤ r) :
    kappa (⊤ : SimpleGraph (Fin 5)) r = 1 / 5 := by
  rw [kappa_eq]
  exact GraphSmallCliques.kappa_K5 r hr

/-- Corollary 5.4: for `n ≥ 2`, `κ_r(K_n)` is transcendental iff `n` is even and `n ≥ 6`. -/
theorem kappa_clique_transcendental_iff (n : ℕ) (hn : 2 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    Transcendental ℚ (kappa (⊤ : SimpleGraph (Fin n)) r) ↔ 6 ≤ n ∧ Even n := by
  rw [kappa_eq]
  exact GraphCliqueArithmetic.kappa_transcendental_iff n hn r hr

/-- Corollary 5.5: if every block is a clique and `G` has an edge, `κ_r(G)` (`r ≥ 2`) is the
constant of the largest block clique. -/
theorem kappa_eq_largest_clique (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∃ u v, G.Adj u v) (hclique : ∀ B ∈ blocks G Finset.univ, G.IsClique (B : Set V))
    (r : ℝ) (hr : 2 ≤ r) :
    kappa G r = kappa (⊤ : SimpleGraph (Fin (largestBlockOrder G))) r := by
  rw [kappa_eq, kappa_eq, largestBlockOrder_eq]
  exact GraphCliqueBlocks.kappa_eq_largest_clique G hG
    (fun B hB => hclique B (by rw [blocks_eq]; exact hB)) r hr

/-- The hypothesis `r ≥ 2` in Corollary 2.9 is needed: the path with two edges has `κ_r < 1`
for `0 < r < 2`. -/
theorem path_kappa_lt_one (r : ℝ) (hr0 : 0 < r) (hr2 : r < 2) : kappa path r < 1 := by
  rw [kappa_eq]
  exact GraphSubquadraticObstruction.path_kappa_lt_one r hr0 hr2

/-! ### Appendix A: the gem -/

/-- Proposition A.1: some weights in `{-1, 0, 1}` on the gem have optimum `H(λ)` at every
nonnegative root `λ` of `P`. -/
theorem gem_ternary_witness :
    ∃ w : gem.edgeSet → ℚ, (∀ e, w e ∈ ({-1, 0, 1} : Set ℚ)) ∧
      ∀ l : ℝ, 0 ≤ l → gemP l = 0 → phi gem (fun e => (w e : ℝ)) = gemH l := by
  exact ⟨GraphGemRationality.weight, GraphGemRationality.weight_range,
    fun l hl hP => GraphGemRationality.phi_integer_witness l hl hP⟩

/-- Proposition A.1: the gem is not universally rational. -/
theorem gem_not_universallyRational : ¬ UniversallyRational gem := by
  exact GraphGemRationality.not_universallyRational

/-- Corollary A.2: `P` has exactly one nonnegative root. -/
theorem gemP_existsUnique_nonneg_root : ∃! l : ℝ, 0 ≤ l ∧ gemP l = 0 := by
  exact GemPositiveRoot.gemP_existsUnique_nonneg_root

/-- Corollary A.2: `H(λ)` is irrational at the nonnegative root of `P`. -/
theorem gemH_irrational_of_nonneg_root (l : ℝ) (hl : 0 ≤ l) (hP : gemP l = 0) :
    Irrational (gemH l) := by
  exact GemPositiveRoot.gemH_irrational_of_nonneg_root l hl hP

end Statements

end BlockAllocation
