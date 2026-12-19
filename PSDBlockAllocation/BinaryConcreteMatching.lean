/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.BinaryRationalMatching
public import PSDBlockAllocation.BinaryConcreteMatchingDecision

/-! # The closed polynomial binary rational-matching machine

Threshold decisions, bisection, signed rational scaling and matching
reconstruction are composed here. The machine takes only two matrices,
and returns its rational optimum together with a zero-one incidence
matrix of an actual optimum matching.
-/

@[expose] public section


namespace UnifiedPSD.BinaryConcreteMatching
open scoped BigOperators
open OAI.BinaryMatching SortedMatchingDoubling
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open OAI.MetricKMedianRecovery.BitMachine.WordOperations

abbrev Word := List Bool
variable {n : ℕ}

noncomputable def run : Word → Word := BinaryRationalMatching.run BinaryConcreteMatchingDecision.run
noncomputable def run_computes : PolyComputes run :=
  BinaryRationalMatching.run_computes BinaryConcreteMatchingDecision.run_computes

theorem run_input (A : Finset (Pair n)) (w : Pair n → ℚ) :
    run (BinaryRationalMatching.input A w) =
      pairBits (BinaryRational.encode (RationalOptionalMatching.value A w),
        RationalMatrix.encode (BinaryOptionalEncoding.maskMatrix (BinaryRationalMatching.selected A w))) :=
  BinaryRationalMatching.run_input BinaryConcreteMatchingDecision.run
    BinaryConcreteMatchingDecision.thresholdContract A w

theorem run_correct (A : Finset (Pair n)) (w : Pair n → ℚ) :
    ∃ M : Finset (Pair n),M⊆A ∧ IsMatching M ∧
      run (BinaryRationalMatching.input A w) = pairBits (BinaryRational.encode (∑ e∈M,w e),
        RationalMatrix.encode (BinaryOptionalEncoding.maskMatrix M)) ∧
      ∀ N,N⊆A → IsMatching N → (∑ e∈N,w e) ≤ ∑ e∈M,w e := by
  obtain ⟨hsub,hmatch,hscore,hmax⟩ := BinaryRationalMatching.selected_correct A w
  refine ⟨BinaryRationalMatching.selected A w,hsub,hmatch,?_,?_⟩
  · rw [run_input,hscore,BinaryRationalMatching.optimum_eq]
  · intro N hNA hN
    rw [hscore]
    exact hmax N hNA hN

end UnifiedPSD.BinaryConcreteMatching
