/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.RationalComputedSharpLaw
public import PSDBlockAllocation.BookGraphIsomorphism

/-! # The computed compact law with local tables indexed by small matchings

Written for the Palomar package. The tables come from `RationalComputedCompactTables.compute` at
the sharp factors; the local tables, indexed there by blocks and pair samples, are added up over
the samples with the same set of edges. The graph models of the blocks are obtained from the
isomorphism hypotheses.
-/

@[expose] public section

open scoped BigOperators

namespace UnifiedPSD.CompactLawStatement

open GraphAllocation GraphBlockGraphs GraphCommonBlockTheorem GraphCommonBlockModels
  GraphPairCapacity GraphPoissonAllocation RationalBlockAdapter RationalCompactSamples
  RationalRankTwoRecipe GeneralPairCapacity PoissonRankTwo RationalEffectiveCut
  BlockComposition MatchingGenerating MatchingHomogeneous RankTwoHomogeneous
  GraphPoweredRetention BookGraphCoordinates ChordalBookStructure

noncomputable section

/-! ## Models of the blocks -/

/-- Relabelling the leaves of a book. -/
def bookRelabel {ι κ : Type*} (e : ι ≃ κ) : (@bookGraph ι) ≃g (@bookGraph κ) where
  toEquiv := Equiv.sumCongr (Equiv.refl Bool) e
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [bookGraph]

/-- `K_{2,m}` with the part of size two indexed by `Fin 2` or by `Bool`. -/
def widthRelabel (I : Type*) :
    completeBipartiteGraph (Fin 2) I ≃g completeBipartiteGraph Bool I where
  toEquiv := Equiv.sumCongr finTwoEquiv (Equiv.refl I)
  map_rel_iff' := by
    rintro (u | u) (v | v) <;> simp [completeBipartiteGraph]

theorem nonempty_model_of_book {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} {a b : V} (h : BookOn G B a b) : Nonempty (Model (G.induce (B : Set V))) :=
  ⟨.book (Fintype.card (BookGraphIsomorphism.Leaves B a b))
    ((bookRelabel (Fintype.equivFin (BookGraphIsomorphism.Leaves B a b)).symm).trans
      (BookGraphIsomorphism.bookIso h))⟩

theorem nonempty_model_of_pentagon {W : Type*} {H : SimpleGraph W}
    (h : Nonempty (SimpleGraph.cycleGraph 5 ≃g H)) : Nonempty (Model H) := by
  obtain ⟨f⟩ := h
  rw [← GraphPentagon.pentagon_eq_cycleGraph] at f
  exact ⟨.pentagon f⟩

theorem nonempty_model_of_width {W : Type*} {H : SimpleGraph W}
    (h : ∃ m : ℕ, 2 ≤ m ∧ Nonempty (completeBipartiteGraph (Fin 2) (Fin m) ≃g H)) :
    Nonempty (Model H) := by
  obtain ⟨m, hm, ⟨f⟩⟩ := h
  exact ⟨.width m hm ((widthRelabel (Fin m)).symm.trans f)⟩

/-! ## The law -/

section Law

variable {V : Type*} [Fintype V]

/-- The matchings with at most two edges. -/
abbrev SmallMatching [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {s : Finset G.edgeSet // IsMatching G s ∧ s.card ≤ 2}

/-- The glued edge set of vertex categories and one small matching per block. -/
def smallState [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Option (BlockIndex G)) × (BlockIndex G → SmallMatching G)) : Finset G.edgeSet :=
  gluedState (fun (_ : BlockIndex G) (s : SmallMatching G) => s.val)
    (fun e => {edgeLeft G e, edgeRight G e}) ω.1 ω.2

theorem mem_smallState [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : (V → Option (BlockIndex G)) × (BlockIndex G → SmallMatching G)) (e : G.edgeSet) :
    e ∈ smallState G ω ↔ ∃ B, ω.1 (edgeLeft G e) = some B ∧ ω.1 (edgeRight G e) = some B ∧
      e ∈ (ω.2 B).val := by
  unfold smallState
  rw [gluedState_mem_iff]
  constructor
  · rintro ⟨B, he, h⟩
    exact ⟨B, h _ (by simp), h _ (by simp), he⟩
  · rintro ⟨B, h1, h2, he⟩
    refine ⟨B, he, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h1
    · rw [Finset.mem_singleton.mp hv]
      exact h2

/-- The compact law of the computed tables, with local tables on small matchings. -/
theorem exists_small_table_law [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype (SmallMatching G)] (models : Models G) (Q : Matrix V V ℚ)
    (hQ : SupportedCorrelation G (realMatrix Q)) :
    ∃ (p : V → Option (BlockIndex G) → ℚ) (w : BlockIndex G → SmallMatching G → ℚ),
      (∀ v c, 0 ≤ p v c) ∧ (∀ v, ∑ c, p v c = 1) ∧
      (∀ B s, 0 ≤ w B s) ∧ (∀ B, ∑ s, w B s = 1) ∧
      (∀ B s, w B s ≠ 0 → ∀ e ∈ s.val, edgeLeft G e ∈ B.val ∧ edgeRight G e ∈ B.val) ∧
      ∃ law : FinitePoissonLaw (smallState G) (sharpMarginal G models (realMatrix Q)),
        (∀ ω, law.weight ω = (((∏ v, p v (ω.1 v)) * (∏ B, w B (ω.2 B)) : ℚ) : ℝ)) ∧
        ∀ a : G.edgeSet → ℝ, (∀ e, 0 ≤ a e) → ∀ k : ℕ,
          homogeneous (smallState G) law.weight a k ≤
            (∑ e, sharpMarginal G models (realMatrix Q) e * a e) ^ k / (k.factorial : ℝ) := by
  classical
  have hρ : ∀ B : BlockIndex G,
      ComputableSharpBlockFactor.blockFactor G B.val = factorTwo (models B) := by
    intro B
    apply Rat.cast_injective (α := ℝ)
    exact (ComputableSharpBlockFactor.blockFactor_model G B.val (models B)).trans
      (factorTwo_cast (models B)).symm
  obtain ⟨out, tab, _, _, data, _, hp, hlocal⟩ :=
    RationalComputedCompactTables.compute_correct G
      (ComputableSharpBlockFactor.blockFactor G) models hρ Q hQ
  choose laws hw using hlocal
  let f : SharedSample G → SmallMatching G := fun s =>
    ⟨sampleState G s, sampleState_matching G s, sampleState_card_le_two G s⟩
  let states : BlockIndex G → SmallMatching G → Finset G.edgeSet := fun _ s => s.val
  let z : BlockIndex G → G.edgeSet → ℝ := extendedMarginals G models data
  let small : ∀ B, FinitePoissonLaw (states B) (z B) := fun B =>
    pushforwardLaw (sampleState G) (states B) f (fun _ => rfl) (z B) (laws B)
  let w : BlockIndex G → SmallMatching G → ℚ := fun B s =>
    ∑ t, if f t = s then tab.w B t else 0
  have hsmall : ∀ B s, (small B).weight s = (w B s : ℝ) := by
    intro B s
    change pushforwardWeight f (laws B).weight s = _
    simp only [pushforwardWeight, w, hw]
    push_cast
    exact Finset.sum_congr rfl (fun t _ => by split <;> simp)
  have hp0 : ∀ v c, (0 : ℝ) ≤ tab.p v c := by
    intro v c
    rw [hp]
    exact_mod_cast categoryMass_nonneg data v c
  have hp1 : ∀ v, (∑ c, (tab.p v c : ℝ)) = 1 := by
    intro v
    simp only [hp]
    exact_mod_cast categoryMass_sum data v
  have hmatch : ∀ B s, matchingSupport
      (fun v e => v ∈ ({edgeLeft G e, edgeRight G e} : Finset V))
      (fun e => e ∈ states B s) := fun _ s => (matching_iff_incidence G _).mp s.property.1
  let raw := glueFinitePoissonLaw (fun v c => (tab.p v c : ℝ)) hp0 hp1 states
    (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z small
  have ht : (fun e => ∑ B, (tab.p (edgeLeft G e) (some B) : ℝ) *
      (tab.p (edgeRight G e) (some B) : ℝ) * z B e) =
      sharpMarginal G models (realMatrix Q) := by
    funext e
    simp only [hp, categoryMass]
    exact allocated_marginal_eq_sharp G models data e
  let law : FinitePoissonLaw (smallState G) (sharpMarginal G models (realMatrix Q)) := {
    weight := raw.weight
    nonneg := raw.nonneg
    normalized := raw.normalized
    marginal := by
      intro e
      rw [← ht]
      exact raw.marginal e
    poisson := by
      intro a ha
      rw [← ht]
      exact raw.poisson a ha }
  refine ⟨tab.p, w, ?_, ?_, ?_, ?_, ?_, law, ?_, ?_⟩
  · intro v c
    exact_mod_cast hp0 v c
  · intro v
    exact_mod_cast hp1 v
  · intro B s
    have h : (0 : ℝ) ≤ w B s := by rw [← hsmall]; exact (small B).nonneg s
    exact_mod_cast h
  · intro B
    have h : (∑ s, (w B s : ℝ)) = 1 := by
      simp_rw [← hsmall]
      exact (small B).normalized
    exact_mod_cast h
  · intro B s hne e he
    by_contra hnot
    have hB : B ≠ edgeOwner G e := by
      intro h
      exact hnot (h ▸ edgeOwner_contains G e)
    have hzero : z B e = 0 := extendedMarginals_nonowner G models data B e hB
    have hsum := (small B).marginal e
    rw [hzero] at hsum
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by
      split
      · exact (small B).nonneg t
      · exact le_rfl)).mp hsum s (Finset.mem_univ s)
    have he' : e ∈ states B s := he
    rw [ite_eq_left he', hsmall] at hterm
    exact hne (by exact_mod_cast hterm)
  · intro ω
    change independentWeight (fun v c => (tab.p v c : ℝ)) ω.1 *
      independentWeight (fun B => (small B).weight) ω.2 = _
    simp only [independentWeight, hsmall, Rat.cast_mul, Rat.cast_prod]
  · intro a ha k
    have h := glueFinitePoissonLaw_homogeneous
      (fun v c => (tab.p v c : ℝ)) hp0 hp1 states
      (edgeLeft G) (edgeRight G) (edge_ne G) hmatch z small
      (fun B a ha k => homogeneous_bounds (states B) (fun s => s.property.2) (z B) (small B) a ha k)
      a ha k
    have hsum : (∑ e, (∑ B, (tab.p (edgeLeft G e) (some B) : ℝ) *
        (tab.p (edgeRight G e) (some B) : ℝ) * z B e) * a e) =
        ∑ e, sharpMarginal G models (realMatrix Q) e * a e := by
      apply Finset.sum_congr rfl
      intro e _
      rw [congrFun ht e]
    rw [hsum] at h
    exact h

/-- The sharp marginal is the retention constant of the block of the edge times the square. -/
theorem sharpMarginal_eq_kappa [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (models : Models G) (Q : Matrix V V ℚ) (e : G.edgeSet) :
    sharpMarginal G models (realMatrix Q) e =
      kappa (G.induce ((edgeOwner G e).val : Set V)) 2 *
        (Q (edgeLeft G e) (edgeRight G e) : ℝ) ^ 2 := by
  rw [sharpMarginal, factorTwo_cast, (models (edgeOwner G e)).kappa_eq_factor 2 le_rfl]
  rfl

/-- The sharp marginals of a rational matrix are rational. -/
theorem sharpMarginal_rational [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (models : Models G) (Q : Matrix V V ℚ) (e : G.edgeSet) :
    sharpMarginal G models (realMatrix Q) e =
      ((factorTwo (models (edgeOwner G e)) * Q (edgeLeft G e) (edgeRight G e) ^ 2 : ℚ) : ℝ) := by
  rw [sharpMarginal]
  push_cast
  rfl

/-- At most `(|E| + 1)²` matchings have at most two edges. -/
theorem card_smallMatching_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype (SmallMatching G)] :
    Fintype.card (SmallMatching G) ≤ (Fintype.card G.edgeSet + 1) ^ 2 := by
  classical
  let T : Finset (Finset G.edgeSet) :=
    (Finset.univ : Finset (Option G.edgeSet × Option G.edgeSet)).image
      (fun p => p.1.toFinset ∪ p.2.toFinset)
  have hT : T.card ≤ (Fintype.card G.edgeSet + 1) ^ 2 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option, pow_two]
  have hmem : ∀ s : SmallMatching G, s.val ∈ T := by
    intro s
    rw [Finset.mem_image]
    have hc : s.val.card = 0 ∨ s.val.card = 1 ∨ s.val.card = 2 := by
      have := s.property.2
      omega
    rcases hc with h | h | h
    · exact ⟨(none, none), Finset.mem_univ _, by rw [Finset.card_eq_zero.mp h]; rfl⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
      exact ⟨(some x, none), Finset.mem_univ _, by rw [hx]; simp⟩
    · obtain ⟨x, y, _, hx⟩ := Finset.card_eq_two.mp h
      exact ⟨(some x, some y), Finset.mem_univ _, by rw [hx]; ext; simp⟩
  calc Fintype.card (SmallMatching G) ≤ Fintype.card T :=
        Fintype.card_le_of_injective (fun s => (⟨s.val, hmem s⟩ : T))
          (fun s t h => Subtype.ext (congrArg (fun q : T => q.val) h))
    _ = T.card := Fintype.card_coe T
    _ ≤ _ := hT

end Law

end

end UnifiedPSD.CompactLawStatement
