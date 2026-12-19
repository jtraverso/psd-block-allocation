/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Rat.Cast.Order

/-! # Fixed rational expressions

Trimmed for the Palomar package: the release also compiles these expressions to the machine
model of complexitylib, through the Beyond Bethe library. Only the expressions and their value
are kept; `BinaryRationalExpressions` compiles them to the stack machines used here.
-/

@[expose] public section


namespace UnifiedPSD.RationalExpressionMachine

inductive Expr (n : ℕ) where
  | var (i : Fin n)
  | const (q : ℚ)
  | add (a b : Expr n)
  | mul (a b : Expr n)
  | neg (a : Expr n)
  | inv (a : Expr n)
  | iteLe (a b yes no : Expr n)

def eval {n : ℕ} (ρ : Fin n → ℚ) : Expr n → ℚ
  | .var i => ρ i
  | .const q => q
  | .add a b => eval ρ a + eval ρ b
  | .mul a b => eval ρ a * eval ρ b
  | .neg a => -eval ρ a
  | .inv a => (eval ρ a)⁻¹
  | .iteLe a b yes no => if eval ρ a ≤ eval ρ b then eval ρ yes else eval ρ no

end UnifiedPSD.RationalExpressionMachine
