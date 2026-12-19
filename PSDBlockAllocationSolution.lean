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
public import PSDBlockAllocation.AlgorithmStatements
public import PSDBlockAllocation.BookFormulaStatement
public import PSDBlockAllocation.CompactLawStatement
public import PSDBlockAllocation.GraphBlockEdgePartition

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

/-! ### Encodings -/

theorem encodeWords_eq (ws : List (List Bool)) :
    encodeWords ws = OAI.MetricKMedianRecovery.BitMachine.WordList.encode ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change true :: pairWord x (encodeWords xs) = _
    rw [ih]
    rfl

theorem encodeRat_eq (q : ℚ) :
    encodeRat q = OAI.MetricKMedianRecovery.BitMachine.BinaryRational.encode q := rfl

theorem encodeVector_eq {n : ℕ} (v : Fin n → ℚ) :
    encodeVector v = OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rowEncode v := by
  rw [OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.rowEncode_eq, ← encodeWords_eq]
  rfl

theorem encodeMatrix_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    encodeMatrix A = OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.encode A := by
  unfold encodeMatrix OAI.MetricKMedianRecovery.BitMachine.RationalMatrix.encode
  rw [encodeWords_eq]
  simp only [encodeVector_eq]

theorem pairWord_eq (x y : List Bool) :
    pairWord x y = OAI.MetricKMedianRecovery.pairBits (x, y) := rfl

theorem encodeInstance_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) : encodeInstance G w = BinaryGlobalAllocation.input G w := by
  unfold encodeInstance BinaryGlobalAllocation.input
  rw [encodeMatrix_eq, encodeMatrix_eq]
  rfl

theorem encodeBook_eq {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    encodeBook a b c = BinaryBookPair.input a b c := by
  unfold encodeBook BinaryBookPair.input
  rw [encodeVector_eq, encodeVector_eq]
  rfl

theorem pairWord_inj {x y x' y' : List Bool} (h : pairWord x y = pairWord x' y') :
    x = x' ∧ y = y' := by
  rw [pairWord_eq, pairWord_eq] at h
  have h1 := congrArg OAI.MetricKMedianRecovery.BitMachine.extractPrefix h
  have h2 := congrArg OAI.MetricKMedianRecovery.BitMachine.discardPrefix h
  simp only [OAI.MetricKMedianRecovery.BitMachine.extractPrefix_pairBits,
    OAI.MetricKMedianRecovery.BitMachine.discardPrefix_pairBits] at h1 h2
  exact ⟨h1, h2⟩

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro p q h
  have h' := congrArg OAI.MetricKMedianRecovery.BitMachine.BinaryRational.decode h
  simpa only [encodeRat_eq,
    OAI.MetricKMedianRecovery.BitMachine.BinaryRational.decode_encode] using h'

theorem encodeWords_injective : Function.Injective encodeWords := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => exact absurd h (List.cons_ne_nil _ _).symm
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => exact absurd h (List.cons_ne_nil _ _)
    | cons y ys =>
      obtain ⟨h1, h2⟩ := pairWord_inj (List.cons.inj h).2
      rw [h1, ih h2]

theorem encodeVector_injective {n : ℕ} : Function.Injective (encodeVector (n := n)) := by
  intro u v h
  have h' := List.ofFn_injective (encodeWords_injective h)
  funext i
  exact encodeRat_injective (congrFun h' i)

theorem encodeMatrix_size {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    {B : Matrix (Fin m) (Fin m) ℚ} (h : encodeMatrix A = encodeMatrix B) : n = m := by
  have h' := congrArg List.length (encodeWords_injective h)
  simpa only [List.length_ofFn] using h'

theorem encodeMatrix_injective {n : ℕ} : Function.Injective (encodeMatrix (n := n)) := by
  intro A B h
  have h' := List.ofFn_injective (encodeWords_injective h)
  funext i
  exact encodeVector_injective (congrFun h' i)

theorem length_encodeRat_le (q : ℚ) (L : ℕ) (hn : q.num.natAbs.size ≤ L) (hd : q.den.size ≤ L) :
    (encodeRat q).length ≤ 3 * L + 3 := by
  rw [encodeRat_eq, OAI.MetricKMedianRecovery.BitMachine.BinaryRational.encode_length]
  omega

theorem length_encodeWords_ofFn_le {n : ℕ} (f : Fin n → List Bool) (K : ℕ)
    (h : ∀ i, (f i).length ≤ K) : (encodeWords (List.ofFn f)).length ≤ n * (2 * K + 2) := by
  rw [encodeWords_eq, OAI.MetricKMedianRecovery.BitMachine.WordList.length_encode, List.map_ofFn,
    List.sum_ofFn, List.length_ofFn]
  have hs : ∑ i, (List.length ∘ f) i ≤ n * K := by
    refine (Finset.sum_le_card_nsmul _ _ K (fun i _ => h i)).trans (le_of_eq ?_)
    simp
  calc 2 * (∑ i, (List.length ∘ f) i) + 2 * n ≤ 2 * (n * K) + 2 * n := by omega
    _ = n * (2 * K + 2) := by ring

theorem length_encodeMatrix_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (L : ℕ)
    (h : ∀ i j, (A i j).num.natAbs.size ≤ L ∧ (A i j).den.size ≤ L) :
    (encodeMatrix A).length ≤ n * (2 * (n * (2 * (3 * L + 3) + 2)) + 2) :=
  length_encodeWords_ofFn_le _ _ (fun i => length_encodeWords_ofFn_le _ _
    (fun j => length_encodeRat_le _ L (h i j).1 (h i j).2))

/-! ### The optimizer class -/

theorem cliqueFree_induce_iff {W : Type*} [DecidableEq W] (G : SimpleGraph W) (B : Finset W) :
    (G.induce (B : Set W)).CliqueFree 3 ↔ (GraphBlockGraphs.blockGraph G B).CliqueFree 3 := by
  constructor
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h {⟨a, hab.2.1⟩, ⟨b, hab.2.2⟩, ⟨c, hac.2.2⟩}
      (SimpleGraph.is3Clique_iff.mpr ⟨⟨a, hab.2.1⟩, ⟨b, hab.2.2⟩, ⟨c, hac.2.2⟩,
        (hab.1 : G.Adj a b), (hac.1 : G.Adj a c), (hbc.1 : G.Adj b c), rfl⟩)
  · intro h s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h {a.val, b.val, c.val} (SimpleGraph.is3Clique_iff.mpr ⟨_, _, _,
      ⟨hab, a.property, b.property⟩, ⟨hac, a.property, c.property⟩,
      ⟨hbc, b.property, c.property⟩, rfl⟩)

theorem bookOn_iff {W : Type*} (G : SimpleGraph W) (S : Finset W) (a b : W) :
    BookOn G S a b ↔ ChordalBookStructure.BookOn G S a b :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem bookOrTriangleFreeBlocks_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    BookOrTriangleFreeBlocks G ↔ GraphBookTriangleDP.BookOrTriangleFreeBlocks G := by
  simp only [BookOrTriangleFreeBlocks, GraphBookTriangleDP.BookOrTriangleFreeBlocks, blocks_eq,
    bookOn_iff, cliqueFree_induce_iff]

/-! ### The book -/

theorem elliptopeSupport_eq (α β γ : ℝ) :
    elliptopeSupport α β γ = TriangleRealSupport.support α β γ := by
  unfold elliptopeSupport TriangleRealSupport.support
  congr 1
  ext v
  constructor
  · rintro ⟨r, s, t, h, rfl⟩
    exact ⟨![r, s, t], h, rfl⟩
  · rintro ⟨p, h, rfl⟩
    exact ⟨p 0, p 1, p 2, h, rfl⟩

theorem pairValue_eq {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) :
    pairValue a b c = fun p => BookFormulaStatement.value (padZero a) (padZero b) c p.1 p.2 := by
  funext p
  simp only [pairValue, BookFormulaStatement.value, elliptopeSupport_eq]

/-! ### Compact laws -/

/-- `keptEdges` for an arbitrary finite family of vertex sets. -/
def keptOf (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V))
    (χ : V → Option F) (σ : F → SmallMatching G) : Finset G.edgeSet :=
  @Finset.filter _ (fun e => ∃ B, χ (edgeLeft G e) = some B ∧ χ (edgeRight G e) = some B ∧
    e ∈ (σ B).val) (fun _ => Classical.propDecidable _) Finset.univ

theorem mem_keptOf (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset (Finset V))
    (χ : V → Option F) (σ : F → SmallMatching G) (e : G.edgeSet) :
    e ∈ keptOf G F χ σ ↔ ∃ B, χ (edgeLeft G e) = some B ∧ χ (edgeRight G e) = some B ∧
      e ∈ (σ B).val :=
  (@Finset.mem_filter _ (fun e => ∃ B, χ (edgeLeft G e) = some B ∧ χ (edgeRight G e) = some B ∧
    e ∈ (σ B).val) (fun _ => Classical.propDecidable _) Finset.univ e).trans
    ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩

theorem nonempty_models (G : SimpleGraph V) [DecidableRel G.Adj] (hG : CommonBlocks G) :
    Nonempty (GraphCommonBlockTheorem.Models G) := by
  have h : ∀ B : GraphBlockGraphs.BlockIndex G,
      Nonempty (GraphCommonBlockModels.Model (G.induce (B.val : Set V))) := by
    intro B
    rcases hG B.val (by rw [blocks_eq]; exact B.property) with ⟨a, b, hb⟩ | h | h
    · exact CompactLawStatement.nonempty_model_of_book ((bookOn_iff G B.val a b).mp hb)
    · exact CompactLawStatement.nonempty_model_of_pentagon h
    · exact CompactLawStatement.nonempty_model_of_width h
  exact ⟨fun B => (h B).some⟩

theorem exists_compact_law_of_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Finset V)) (hF : F = FiniteBlockDecomposition.blocks G Finset.univ)
    (hG : CommonBlocks G) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (fun u v => (Q u v : ℝ))) :
    ∃ (p : V → Option F → ℚ) (w : F → SmallMatching G → ℚ) (z : G.edgeSet → ℚ),
      (∀ v c, 0 ≤ p v c) ∧ (∀ v, ∑ c, p v c = 1) ∧
      (∀ B s, 0 ≤ w B s) ∧ (∀ B, ∑ s, w B s = 1) ∧
      (∀ B s, w B s ≠ 0 → ∀ e ∈ s.val, edgeLeft G e ∈ B.val ∧ edgeRight G e ∈ B.val) ∧
      (∀ e, ∃ B ∈ F, edgeLeft G e ∈ B ∧ edgeRight G e ∈ B ∧
        (z e : ℝ) = kappa (G.induce (B : Set V)) 2 * (Q (edgeLeft G e) (edgeRight G e) : ℝ) ^ 2) ∧
      IsPoissonWeight (fun ω : (V → Option F) × (F → SmallMatching G) => keptOf G F ω.1 ω.2)
        (fun e => (z e : ℝ)) (fun ω => (((∏ v, p v (ω.1 v)) * ∏ B, w B (ω.2 B) : ℚ) : ℝ)) ∧
      ∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
        homogeneousMoment (fun ω : (V → Option F) × (F → SmallMatching G) => keptOf G F ω.1 ω.2)
          (fun ω => (((∏ v, p v (ω.1 v)) * ∏ B, w B (ω.2 B) : ℚ) : ℝ)) a k ≤
          (∑ e, (z e : ℝ) * a e) ^ k / (k.factorial : ℝ) := by
  subst hF
  let order : LinearOrder V :=
    LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hdec : ‹DecidableEq V› = @LinearOrder.toDecidableEq V order := Subsingleton.elim _ _
  subst hdec
  obtain ⟨models⟩ := nonempty_models G hG
  let : Fintype (CompactLawStatement.SmallMatching G) :=
    inferInstanceAs (Fintype (SmallMatching G))
  obtain ⟨p, w, hp, hp1, hw, hw1, hsupp, law, hlaw, hhom⟩ :=
    CompactLawStatement.exists_small_table_law G models Q hQ
  have hstate : (fun ω : (V → Option (GraphBlockGraphs.BlockIndex G)) ×
      (GraphBlockGraphs.BlockIndex G → SmallMatching G) =>
        keptOf G (FiniteBlockDecomposition.blocks G Finset.univ) ω.1 ω.2) =
      CompactLawStatement.smallState G := by
    funext ω
    ext e
    rw [mem_keptOf]
    exact (CompactLawStatement.mem_smallState G ω e).symm
  have hweight : (fun ω : (V → Option (GraphBlockGraphs.BlockIndex G)) ×
      (GraphBlockGraphs.BlockIndex G → SmallMatching G) =>
        (((∏ v, p v (ω.1 v)) * ∏ B, w B (ω.2 B) : ℚ) : ℝ)) = law.weight :=
    funext (fun ω => (hlaw ω).symm)
  refine ⟨p, w, fun e => RationalRankTwoRecipe.factorTwo
    (models (GraphBlockGraphs.edgeOwner G e)) * Q (edgeLeft G e) (edgeRight G e) ^ 2,
    hp, hp1, hw, hw1, hsupp, ?_, ?_, ?_⟩
  · intro e
    refine ⟨(GraphBlockGraphs.edgeOwner G e).val, (GraphBlockGraphs.edgeOwner G e).property,
      (GraphBlockGraphs.edgeOwner_contains G e).1, (GraphBlockGraphs.edgeOwner_contains G e).2, ?_⟩
    rw [kappa_eq]
    exact (CompactLawStatement.sharpMarginal_rational G models Q e).symm.trans
      (CompactLawStatement.sharpMarginal_eq_kappa G models Q e)
  · have hz : (fun e : G.edgeSet => ((RationalRankTwoRecipe.factorTwo
        (models (GraphBlockGraphs.edgeOwner G e)) *
          Q (edgeLeft G e) (edgeRight G e) ^ 2 : ℚ) : ℝ)) =
        RationalRankTwoRecipe.sharpMarginal G models (RationalEffectiveCut.realMatrix Q) :=
      funext (fun e => (CompactLawStatement.sharpMarginal_rational G models Q e).symm)
    rw [hstate, hweight, hz]
    exact ⟨law.nonneg, law.normalized, law.marginal, law.poisson⟩
  · intro a ha k
    rw [hstate, hweight]
    have h := hhom a ha k
    simp only [CompactLawStatement.sharpMarginal_rational] at h
    exact h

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
  rw [blocks_eq] at hr ht₀ ht₁ ⊢
  simp only [kappa_eq]
  rw [← GraphLocalityTheorems.heterogeneous_retention_iff_induced G r t hr ht₀ ht₁]
  constructor
  · intro h R hR
    refine (poissonAdmissible_iff G _).1 (h R hR _ ?_)
    intro B hB e hu hv
    have ho : (⟨B, hB⟩ : GraphBlockGraphs.BlockIndex G) = GraphBlockGraphs.edgeOwner G e :=
      GraphBlockGraphs.edgeOwner_unique G e ⟨B, hB⟩ hu hv
    unfold GraphBlockLocality.blockMarginal
    rw [← ho]
    rfl
  · intro h R hR z hz
    have hz' : z = GraphBlockLocality.blockMarginal G r t R := by
      funext e
      exact hz _ (GraphBlockGraphs.edgeOwner G e).property e
        (GraphBlockGraphs.edgeOwner_contains G e).1 (GraphBlockGraphs.edgeOwner_contains G e).2
    rw [hz']
    exact (poissonAdmissible_iff G _).2 (h R hR)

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

/-! ### Section 3: the book oracle and the polynomial-time optimizer -/

/-- Proposition 3.2, formula (3.3): for all real coefficients and every `m ≥ 0`, the optimum of
the book with `m` leaves is the largest of the values of the pairs `i < j` of the `m + 2`
coordinates, and there are `(m + 2).choose 2` such pairs. -/
theorem book_formula {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) :
    IsGreatest (pairValue a b c '' {p | p.1 < p.2}) (bookOptimum a b c) ∧
      (Finset.univ.filter (fun p : Fin (m + 2) × Fin (m + 2) => p.1 < p.2)).card =
        (m + 2).choose 2 := by
  constructor
  · rw [pairValue_eq]
    exact BookFormulaStatement.isGreatest_pair_values a b c
  · simpa using Fintype.card_product_filter_lt (α := Fin (m + 2))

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
  refine ⟨AlgorithmStatements.bookOracle,
    AlgorithmStatements.exists_tm2 AlgorithmStatements.bookOracle_computes, ?_⟩
  intro m a b c
  obtain ⟨value, zxy, zx, zy, hcode, R, hR, hxy, hx, hy, hval, hmax⟩ :=
    AlgorithmStatements.bookOracle_correct a b c
  refine ⟨value, zxy, zx, zy, ?_, ?_, R, hR, hxy, hx, hy, hval⟩
  · rw [encodeBook_eq, hcode]
    unfold encodeBookSolution
    rw [encodeVector_eq, encodeVector_eq]
    rfl
  · refine IsGreatest.csSup_eq ⟨⟨R, hR, hval⟩, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hmax T hT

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
  refine ⟨AlgorithmStatements.optimizer,
    AlgorithmStatements.exists_tm2 AlgorithmStatements.optimizer_computes, ?_⟩
  intro n G _ w
  rw [encodeInstance_eq, bookOrTriangleFreeBlocks_iff]
  refine ⟨fun hG => ?_, fun hG => AlgorithmStatements.optimizer_reject G w hG⟩
  obtain ⟨value, Q, hcode, hphi, hR⟩ := AlgorithmStatements.optimizer_correct G w hG
  refine ⟨value, Q, ?_, hphi, hR⟩
  rw [hcode]
  unfold encodeSolution
  rw [encodeMatrix_eq]
  rfl

/-- The output words of the optimizer are nonempty and determine the value and the matrix. -/
theorem encodeSolution_ne_nil_and_injective {n : ℕ} :
    (∀ (value : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ), encodeSolution value Q ≠ []) ∧
      Function.Injective (fun p : ℚ × Matrix (Fin n) (Fin n) ℚ => encodeSolution p.1 p.2) := by
  constructor
  · intro value Q h
    have h' := congrArg List.length h
    simp [encodeSolution, pairWord] at h'
  · rintro ⟨p, P⟩ ⟨q, Q⟩ h
    obtain ⟨h1, h2⟩ := pairWord_inj h
    exact Prod.ext (encodeRat_injective h1) (encodeMatrix_injective h2)

/-- The input word of the optimizer determines the number of vertices, the graph and the
weights. -/
theorem encodeInstance_injective {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (z : H.edgeSet → ℚ)
    (h : encodeInstance G w = encodeInstance H z) :
    ∃ hnm : n = m, (∀ u v, G.Adj u v ↔ H.Adj (Fin.cast hnm u) (Fin.cast hnm v)) ∧
      ∀ u v, weightMatrix G w u v = weightMatrix H z (Fin.cast hnm u) (Fin.cast hnm v) := by
  obtain ⟨h1, h2⟩ := pairWord_inj h
  have hnm := encodeMatrix_size h1
  subst hnm
  refine ⟨rfl, ?_, ?_⟩
  · intro u v
    have huv := congrFun (congrFun (encodeMatrix_injective h1) u) v
    simp only [adjacencyMatrix] at huv
    change G.Adj u v ↔ H.Adj u v
    by_cases hg : G.Adj u v <;> by_cases hh : H.Adj u v <;> simp_all
  · intro u v
    exact congrFun (congrFun (encodeMatrix_injective h2) u) v

/-- The input word has length at most `12 (L + 6) n² + 6 n + 1` when the numerators and
denominators of the weights have at most `L ≥ 1` binary digits. -/
theorem length_encodeInstance_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (L : ℕ) (hL : 1 ≤ L)
    (hw : ∀ e, (w e).num.natAbs.size ≤ L ∧ (w e).den.size ≤ L) :
    (encodeInstance G w).length ≤ 12 * (L + 6) * n ^ 2 + 6 * n + 1 := by
  have ha : (encodeMatrix (adjacencyMatrix G)).length ≤
      n * (2 * (n * (2 * (3 * 1 + 3) + 2)) + 2) := by
    apply length_encodeMatrix_le
    intro i j
    unfold adjacencyMatrix
    split <;> simp
  have hb : (encodeMatrix (weightMatrix G w)).length ≤
      n * (2 * (n * (2 * (3 * L + 3) + 2)) + 2) := by
    apply length_encodeMatrix_le
    intro i j
    unfold weightMatrix
    split
    · exact hw _
    · exact ⟨by simp, by simpa using hL⟩
  have hlen : (encodeInstance G w).length =
      2 * (encodeMatrix (adjacencyMatrix G)).length + 1 +
        (encodeMatrix (weightMatrix G w)).length := by
    rw [encodeInstance, pairWord_eq]
    exact OAI.MetricKMedianRecovery.BitMachine.pairBits_length _
  rw [hlen]
  calc _ ≤ 2 * (n * (2 * (n * (2 * (3 * 1 + 3) + 2)) + 2)) + 1 +
        n * (2 * (n * (2 * (3 * L + 3) + 2)) + 2) := by omega
    _ = 12 * (L + 6) * n ^ 2 + 6 * n + 1 := by ring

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
  exact exists_compact_law_of_eq G (blocks G Finset.univ) (blocks_eq G _) hG Q hQ

/-- Size of the two tables: at most one block per edge, and at most `(|E| + 1)²` matchings with
at most two edges. -/
theorem compact_table_size (G : SimpleGraph V) [DecidableRel G.Adj] :
    (blocks G (Finset.univ : Finset V)).card ≤ Fintype.card G.edgeSet ∧
      Fintype.card (SmallMatching G) ≤ (Fintype.card G.edgeSet + 1) ^ 2 := by
  constructor
  · rw [blocks_eq]
    exact GraphBlockEdgePartition.blocks_finset_card_le_edges G
  · let : Fintype (CompactLawStatement.SmallMatching G) :=
      inferInstanceAs (Fintype (SmallMatching G))
    exact CompactLawStatement.card_smallMatching_le G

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
