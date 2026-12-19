/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.BookRealOracle

/-! # Formula (3.3) with the coordinates in their printed order

Written for the Palomar package. `BookRealOracle` states the formula over pairs of coordinates of
the book (hubs and leaves, in an unspecified order). Here the coordinates are the `m` leaves
followed by the two residual directions, as in the paper.
-/

@[expose] public section

open scoped BigOperators

namespace UnifiedPSD.BookFormulaStatement

open BookPairImages BookGraphCoordinates BookGraphReduction BookRationalOracle BookRealOracle
  GraphAllocation GraphRationality

noncomputable section

/-- Leaves first, then the two hubs (residual directions). -/
def coordinateOrder (m : ℕ) : BookVertex (Fin m) ≃ Fin (m + 2) :=
  ((Equiv.sumComm Bool (Fin m)).trans
    (Equiv.sumCongr (Equiv.refl (Fin m)) finTwoEquiv.symm)).trans finSumFinEquiv

theorem append_coordinateOrder {m : ℕ} (a : Fin m → ℝ) (v : BookVertex (Fin m)) :
    Fin.append a (fun _ : Fin 2 => (0 : ℝ)) (coordinateOrder m v) = liftLeaf a v := by
  cases v with
  | inl v => simp [coordinateOrder, liftLeaf]
  | inr v => simp [coordinateOrder, liftLeaf]

/-- The value of a pair of coordinates. -/
def value {I : Type*} (a b : I → ℝ) (c : ℝ) (i j : I) : ℝ :=
  (a i + a j + b i + b j + c + TriangleRealSupport.support (a i - a j) (b i - b j) c) / 2

theorem support_neg (a b c : ℝ) :
    TriangleRealSupport.support (-a) (-b) c = TriangleRealSupport.support a b c := by
  have h : TriangleRealSupport.scalar (-a) (-b) c = TriangleRealSupport.scalar a b c := by
    funext t
    simp [TriangleRealSupport.scalar, TriangleSupportScalar.radicand]
  rw [TriangleRealSupport.support_eq_scalar_maximum, TriangleRealSupport.support_eq_scalar_maximum,
    h]

theorem value_comm {I : Type*} (a b : I → ℝ) (c : ℝ) (i j : I) :
    value a b c i j = value a b c j i := by
  have h := support_neg (a j - a i) (b j - b i) c
  rw [neg_sub, neg_sub] at h
  unfold value
  rw [h]
  ring

theorem value_coordinateOrder {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) (u v : BookVertex (Fin m)) :
    value (Fin.append a (fun _ : Fin 2 => (0 : ℝ))) (Fin.append b (fun _ : Fin 2 => (0 : ℝ))) c
      (coordinateOrder m u) (coordinateOrder m v) = value (liftLeaf a) (liftLeaf b) c u v := by
  simp only [value, append_coordinateOrder]

theorem phi_eq_bookObjective {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) :
    phi bookGraph (graphWeight a b c) =
      sSup (bookObjective a b c '' {R | SupportedCorrelation (@bookGraph (Fin m)) R}) := by
  have h : GraphRationality.objective bookGraph (graphWeight a b c) ''
        {R | SupportedCorrelation (@bookGraph (Fin m)) R} =
      bookObjective a b c '' {R | SupportedCorrelation (@bookGraph (Fin m)) R} :=
    Set.image_congr (fun R hR => (graph_objective a b c R hR).trans (bookLinear_raw a b c R))
  rw [← h]
  rfl

/-- Formula (3.3), attained, with ordered pairs `i < j` of `m + 2` coordinates. -/
theorem isGreatest_pair_values {m : ℕ} (a b : Fin m → ℝ) (c : ℝ) :
    IsGreatest ((fun p : Fin (m + 2) × Fin (m + 2) =>
        value (Fin.append a (fun _ : Fin 2 => (0 : ℝ))) (Fin.append b (fun _ : Fin 2 => (0 : ℝ))) c
          p.1 p.2) '' {p | p.1 < p.2})
      (sSup (bookObjective a b c '' {R | SupportedCorrelation (@bookGraph (Fin m)) R})) := by
  rw [← phi_eq_bookObjective]
  constructor
  · obtain ⟨P, hP⟩ := optimal_pair a b c
    have hne : coordinateOrder m P.val.1 ≠ coordinateOrder m P.val.2 :=
      fun h => pair_ne P ((coordinateOrder m).injective h)
    have hv : phi bookGraph (graphWeight a b c) =
        value (liftLeaf a) (liftLeaf b) c P.val.1 P.val.2 := hP
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(_, _), h, (value_coordinateOrder a b c _ _).trans hv.symm⟩
    · exact ⟨(_, _), h, ((value_coordinateOrder a b c _ _).trans (value_comm _ _ _ _ _)).trans
        hv.symm⟩
  · rintro _ ⟨⟨i, j⟩, hij, rfl⟩
    obtain ⟨u, rfl⟩ := (coordinateOrder m).surjective i
    obtain ⟨v, rfl⟩ := (coordinateOrder m).surjective j
    have huv : u ≠ v := by
      rintro rfl
      exact lt_irrefl _ (show coordinateOrder m u < coordinateOrder m u from hij)
    change value _ _ c (coordinateOrder m u) (coordinateOrder m v) ≤ _
    rw [value_coordinateOrder]
    rcases lt_or_gt_of_ne (fun h => huv (coordinateIndex.injective h)) with h | h
    · exact pairValue_le_phi a b c ⟨(u, v), h⟩
    · rw [value_comm]
      exact pairValue_le_phi a b c ⟨(v, u), h⟩

end

end UnifiedPSD.BookFormulaStatement
