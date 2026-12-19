/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.BinaryGraphOptimizer
public import PSDBlockAllocation.BinaryBookRecord

/-! # The optimizer and the book oracle with plain output words

Written for the Palomar package. The machines are those of `BinaryGraphOptimizer` and
`BinaryBookPadded`; this module only composes them with projections, so that the output words are
the value and the rational squares (without the block assignment and the pair record), and reads
off the correctness theorems.
-/

@[expose] public section

namespace UnifiedPSD.AlgorithmStatements

open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations
open OAI.MetricKMedianRecovery.BitMachine.WordList
open GraphAllocation GraphRationality BookGraphCoordinates BookGraphReduction

attribute [local irreducible] BinaryBookPadded.run BinaryGraphOptimizer.run
  BinaryGraphOptimizer.recognize mapWith BinaryBookRecord.leaf BinaryBookRecord.field

/-- The machines of `PolyComputes` are Mathlib machines with binary stacks. -/
theorem exists_tm2 {f : List Bool → List Bool} (h : PolyComputes f) :
    ∃ c : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) id f,
      ∀ k : c.tm.K, Finite (c.tm.Γ k) :=
  ⟨h.toTM2, fun _ => inferInstanceAs (Finite Bool)⟩

/-! ## The graph optimizer -/

/-- Value and squared matrix, or the empty word outside the class. -/
noncomputable def optimizer (x : List Bool) : List Bool :=
  if BinaryGraphOptimizer.recognize x then
    pairBits (extractPrefix (BinaryGraphOptimizer.run x),
      extractPrefix (discardPrefix (BinaryGraphOptimizer.run x)))
  else []

noncomputable def optimizer_computes : PolyComputes optimizer :=
  BinaryGraphOptimizer.recognize_computes.cond
    ((BinaryGraphOptimizer.run_computes.comp extractPrefix_computes).pair
      ((BinaryGraphOptimizer.run_computes.comp discardPrefix_computes).comp
        extractPrefix_computes))
    (const_computes [])

theorem optimizer_correct {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : GraphBookTriangleDP.BookOrTriangleFreeBlocks G) :
    ∃ (value : ℚ) (Q : Matrix (Fin n) (Fin n) ℚ),
      optimizer (BinaryGlobalAllocation.input G w) =
        pairBits (BinaryRational.encode value, RationalMatrix.encode Q) ∧
      phi G (fun e => (w e : ℝ)) = (value : ℝ) ∧
      ∃ R : Matrix (Fin n) (Fin n) ℝ, SupportedCorrelation G R ∧
        (∀ u v, R u v ^ 2 = (Q u v : ℝ)) ∧
        objective G (fun e => (w e : ℝ)) R = (value : ℝ) := by
  obtain ⟨result, Q, hrun, _, hphi, hR⟩ := BinaryGraphOptimizer.run_correct G w
    ((GraphClassAlgorithm.classTest_eq_true G).mpr hG)
  refine ⟨result.1, Q, ?_, hphi, hR⟩
  rw [optimizer, ite_eq_left ((BinaryGraphOptimizer.recognize_correct G w).mpr hG), hrun]
  simp only [BinaryGlobalAllocation.outputCode, extractPrefix_pairBits, discardPrefix_pairBits]

theorem optimizer_reject {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : G.edgeSet → ℚ) (hG : ¬ GraphBookTriangleDP.BookOrTriangleFreeBlocks G) :
    optimizer (BinaryGlobalAllocation.input G w) = [] := by
  rw [optimizer, ite_eq_right
    (fun h => hG ((BinaryGraphOptimizer.recognize_correct G w).mp h))]

/-! ## The book oracle -/

/-- The pair record together with the list of leaf indices. -/
noncomputable def leafInput (x : List Bool) : List Bool :=
  pairBits (BinaryBookPadded.run x, Indices.run (extractPrefix x))

noncomputable def leafInput_computes : PolyComputes leafInput :=
  BinaryBookPadded.run_computes.pair (extractPrefix_computes.comp Indices.run_computes)

/-- The squares of the entries between one hub and all leaves, read from the pair record. -/
noncomputable def leafSquares (side : Bool) : List Bool → List Bool :=
  mapWith (BinaryBookRecord.leaf side) ∘ leafInput

noncomputable def leafSquares_computes (side : Bool) : PolyComputes (leafSquares side) :=
  PolyComputes.comp (f := leafInput) (g := mapWith (BinaryBookRecord.leaf side))
    leafInput_computes (mapWith_computes (BinaryBookRecord.leaf_computes side))

/-- Value, hub-hub square, and the two vectors of hub-leaf squares. -/
noncomputable def bookOracle (x : List Bool) : List Bool :=
  pairBits (extractPrefix (BinaryBookPadded.run x),
    pairBits (BinaryBookRecord.field 4 (BinaryBookPadded.run x),
      pairBits (leafSquares false x, leafSquares true x)))

noncomputable def bookOracle_computes : PolyComputes bookOracle :=
  (BinaryBookPadded.run_computes.comp extractPrefix_computes).pair
    ((BinaryBookPadded.run_computes.comp (BinaryBookRecord.field_computes 4)).pair
      ((leafSquares_computes false).pair (leafSquares_computes true)))

theorem bookOracle_correct {m : ℕ} (a b : Fin m → ℚ) (c : ℚ) :
    ∃ (value zxy : ℚ) (zx zy : Fin m → ℚ),
      bookOracle (BinaryBookPair.input a b c) =
        pairBits (BinaryRational.encode value, pairBits (BinaryRational.encode zxy,
          pairBits (RationalMatrix.rowEncode zx, RationalMatrix.rowEncode zy))) ∧
      ∃ R : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
        SupportedCorrelation bookGraph R ∧
        R (.inl false) (.inl true) ^ 2 = (zxy : ℝ) ∧
        (∀ i, R (.inl false) (.inr i) ^ 2 = (zx i : ℝ)) ∧
        (∀ i, R (.inl true) (.inr i) ^ 2 = (zy i : ℝ)) ∧
        bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c R = (value : ℝ) ∧
        ∀ T : Matrix (BookVertex (Fin m)) (BookVertex (Fin m)) ℝ,
          SupportedCorrelation bookGraph T →
          bookObjective (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) c T ≤ (value : ℝ) := by
  obtain ⟨i, j, _, hrun, R, hR, hsq, hval, hmax⟩ := BinaryBookPadded.run_realized a b c
  have hleaf (side : Bool) : leafSquares side (BinaryBookPair.input a b c) =
      RationalMatrix.rowEncode (fun v => (BinaryBookPadded.pairOutput a b c i j).z
        (some (if side then Sum.inr v else Sum.inl v))) := by
    rw [leafSquares, Function.comp_apply, leafInput, hrun, BinaryBookPair.input_first, RationalMatrix.rowEncode_eq, indices_ofFn,
      mapWith_ofFn, RationalMatrix.rowEncode_eq]
    simp only [BinaryBookRecord.leaf_record]
  refine ⟨(BinaryBookPadded.pairOutput a b c i j).value,
    (BinaryBookPadded.pairOutput a b c i j).z none,
    fun v => (BinaryBookPadded.pairOutput a b c i j).z (some (.inl v)),
    fun v => (BinaryBookPadded.pairOutput a b c i j).z (some (.inr v)), ?_, R, hR, ?_, ?_, ?_,
    hval, hmax⟩
  · rw [bookOracle, hleaf, hleaf, hrun, BinaryBookRecord.coupling_record]
    simp only [BinaryBookPair.recordCode, BinaryRationalArgmax.code, extractPrefix_pairBits,
      Bool.false_eq_true, ite_true, ite_false]
    rfl
  · simpa [BookDirectMatrix.squaredMatrix] using hsq (.inl false) (.inl true)
  · intro v
    simpa [BookDirectMatrix.squaredMatrix] using hsq (.inl false) (.inr v)
  · intro v
    simpa [BookDirectMatrix.squaredMatrix] using hsq (.inl true) (.inr v)

end UnifiedPSD.AlgorithmStatements
