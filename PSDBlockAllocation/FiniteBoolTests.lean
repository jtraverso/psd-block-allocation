/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Finset.Basic

/-! # Executable Boolean quantification over finite sets

The bounded quantifiers use the constructive finite-set decidability
instances. In particular, no noncomputable list representative is chosen.
-/

@[expose] public section


namespace UnifiedPSD.FiniteBoolTests

variable {α : Type*}

def all (S : Finset α) (p : α → Bool) : Bool :=
  decide (∀ a ∈ S, p a = true)

def any (S : Finset α) (p : α → Bool) : Bool :=
  decide (∃ a ∈ S, p a = true)

@[simp] theorem all_eq_true (S : Finset α) (p : α → Bool) :
    all S p = true ↔ ∀ a ∈ S, p a = true := by
  simp only [all, decide_eq_true_eq]

@[simp] theorem any_eq_true (S : Finset α) (p : α → Bool) :
    any S p = true ↔ ∃ a ∈ S, p a = true := by
  simp only [any, decide_eq_true_eq]

end UnifiedPSD.FiniteBoolTests
