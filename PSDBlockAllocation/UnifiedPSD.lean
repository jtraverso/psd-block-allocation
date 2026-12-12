/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PSDBlockAllocation.UnifiedPSD.BlockComposition
public import PSDBlockAllocation.UnifiedPSD.PoissonRankTwo
public import PSDBlockAllocation.UnifiedPSD.MatchingGenerating
public import PSDBlockAllocation.UnifiedPSD.C4Gram
public import PSDBlockAllocation.UnifiedPSD.BookPoisson
public import PSDBlockAllocation.UnifiedPSD.DeterministicSelection
public import PSDBlockAllocation.UnifiedPSD.GramSplit
public import PSDBlockAllocation.UnifiedPSD.GemAlgebra

/-!
# Paper IV: the original `UnifiedPSD` modules

The imports above contain the checked finite-law constructions, the analytic cut split, and
the local applications (square and book laws, gem scalar arithmetic). See `formalization.yaml`
for the exact boundary of the formalized results.
-/

@[expose] public section

