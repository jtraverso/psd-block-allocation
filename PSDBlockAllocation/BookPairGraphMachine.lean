/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.BookRationalOracle
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Coordinates of the book: reindexing lemmas and the order hubs, leaves

Trimmed for the Palomar package: the graph form of the book machine in the model of
complexitylib (`bookProgram_graph_polytime`) is omitted; `BinaryBookPadded` has the book
optimizer in the machine model used here.
-/

@[expose] public section


open scoped BigOperators

namespace UnifiedPSD.BookPairGraphMachine

open BookGraphCoordinates BookGraphReduction BookRationalOracle
  BookPoisson DiagonalCouplingSupport RationalDiagonalMaximum GraphAllocation

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

theorem normSq_equiv (e : I ≃ J) (u : J → ℝ) :
    normSq (fun i => u (e i)) = normSq u := e.sum_comp (fun j => (u j) ^ 2)

theorem coupling_equiv (e : I ≃ J) (d u v : J → ℝ) :
    coupling (fun i => d (e i)) (fun i => u (e i)) (fun i => v (e i)) = coupling d u v :=
  e.sum_comp (fun j => d j * u j * v j)

theorem objective_equiv (e : I ≃ J) (a b d : J → ℝ) (c : ℝ) (u v : J → ℝ) :
    objective (fun i => a (e i)) (fun i => b (e i)) (fun i => d (e i)) c
      (fun i => u (e i)) (fun i => v (e i)) = objective a b d c u v := by
  unfold objective diagonalValue coupling
  rw [e.sum_comp (fun j => a j * (u j) ^ 2),
    e.sum_comp (fun j => b j * (v j) ^ 2), e.sum_comp (fun j => d j * u j * v j)]

/-- Explicit ordering: the two hub coordinates, followed by the leaves. -/
def bookCoordinateEquiv (m : ℕ) : BookVertex (Fin m) ≃ Fin (2 + m) :=
  (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl (Fin m))).trans finSumFinEquiv

end
end UnifiedPSD.BookPairGraphMachine
