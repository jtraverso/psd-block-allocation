# Deduplication report — Paper IV Preprint 1.0.1 package, complete version

Source: `jtraverso/lovasz-theta`, tag `paper-iv-v1.0.1` (commits `6b69e48`, `6edcd6d`),
`preprints/PSD-QUADRATIC-IV/05_formalization/source/lean/`: 1,136 `.lean` files, root `PaperIV`
(44 direct imports, public import closure 1,079 modules).

Rule: Palomar rejects packages that re-declare code already registered (renaming is not
enough). Every source directory was therefore classified and compared with the registered
entries at the level of declaration names and full declaration signatures (text up to `:=`),
not only module names.

## 1. Classification of the source tree

| Directory / module(s) | Files | In `PaperIV` closure | Class | Origin and evidence | Treatment in this package |
|---|---:|---:|---|---|---|
| top level (`*.lean`, without `UnifiedPSD.lean`, `ChordalDirac.lean`) | 500 | 443 (incl. the root `PaperIV`) | (a) author's Paper IV code | author's own (Certo-generated identity modules `HouseWeightedSos`, `C5FourEdge`, `C5FullSupport` included) | 430 shipped (see §2), 4 of them trimmed (§3); 5 runtime tests (`RationalEffectiveDescentExamples`, `RationalScheduledExamples`, `RationalComputedLawExamples`, `RationalComputedSharpExamples`, `ConcreteGraphOptimizerExamples`: `#eval`, no theorems) kept as `checks/*.lean.txt`; 7 omitted with the root `PaperIV` (§3); 58 outside the closure (audit/diagnostic tools, `#check` probes: `ApiProbe`, `SeriesProbe`, `CheckLocalClock`, `CheckRationalComplexity`, `*Audit`, `PaperIV*Tools`, `PaperIVFinalAudit`, …) omitted |
| `UnifiedPSD/` + `UnifiedPSD.lean` | 9 | 9 | (a) author's Paper IV code | author's own | all shipped |
| `ChordalDirac.lean` | 1 | 1 | (b) registered | byte-identical (modulo the module header) to `GraphClassesLib/Erdos81PaperIIContrib/Chordal.lean` of **jtraverso/chordal-split-threshold-graphs @ ed65dcd** (PALOMAR-2026-10-18-000006); it is the LeanPool `Erdos81PaperIIContrib/Chordal.lean` supplier named in `audit/CHORDAL-SOURCE-PROVENANCE.md` | removed; `require chordal_classes` @ `ed65dcdc7339767d3e8e412420abbf54eae65ddb`; `ChordalSeparators` imports `GraphClassesLib.Erdos81PaperIIContrib.Chordal` |
| `Poisson/` | 32 | 32 | (b) registered | earlier copy of **jtraverso/poisson-matchings** (PALOMAR-2026-12-11-000022, v1 @ 05dce6a, `project_path: formalization`): all 345 declarations exist with the same names in the registered sources (336 identical first lines; the registered version moved `inclusionMass`, `transform`, `compatibleWeight`, `pairCompatible`, … into `Poisson.Spec`, same namespace `PoissonMatching`/`PoissonRoute`) | removed; `require poisson_matching` @ `22d24d9d7cb1bf958e27960e29a49b83fd3ca444` = 05dce6a plus a root `lakefile.toml` with `srcDir = "formalization"` (Lean sources byte-identical; registered as version 2 of 000022), **no `subDir`** |
| `MatchingPolytope/` | 12 | 12 | (b) registered | **jtraverso/edmonds-matching-polytope @ 94dd85a**, the commit required by the registered Paper II entry PALOMAR-2026-12-10-000051 (`palomar/paper-ii-1.0`); 8 files byte-identical, 4 (`PSDConsequences`, `PSDEdmonds`, `PSDMatrix`, `PSDPowers`) differ only in `omit … in` lines, `let`/`letI`, a `simp` lemma list and an unused-variable underscore — same declarations. The registered Edmonds entry (PALOMAR-2026-10-28-000010 @ 6198b83) has the first 7 files. | removed; `require edmonds_matching_polytope` @ `94dd85abf873f58861bb0ab5bd24a83079c7a149` (as in Paper II) |
| `LeanPool/MaxFlowMinCut.lean` | 1 | 1 | (b) registered | byte-identical (trailing newline) to `LeanPool/MaxFlowMinCut.lean` of **jtraverso/dross-fractional-triangle-decomposition @ 7720b7b** (PALOMAR-2026-10-15-000008) | removed; `require dross` @ `7720b7b591e606d5a56f1d935d8be650dcbf6c6f` |
| `BaranyaiLib/IntegralFlow.lean` | 1 | 1 | (b) registered | byte-identical (trailing newline) to **jtraverso/baranyai-theorem @ 0ff6d6f** (PALOMAR-2026-11-06-000003) | removed; `require baranyai_factorization` @ `0ff6d6f4005b0b68114e0b99e6d342742918b629` |
| `GaleHoffmanLib/` | 2 | 2 | (b) registered | byte-identical (trailing newline) to **jtraverso/gale-hoffman-feasibility @ fa52c29** (PALOMAR-2026-11-06-000015) | removed; only the `PaperIV` root imports it (no shipped module needs it), so no `require` |
| `LeanPool/BeyondBethe/BeyondBethe/` | 46 | 46 | (b) registered, third-party | Nima Anari's *Beyond Bethe* permanent approximation, **registered as PALOMAR-2026-08-29-000006** (nimaanari/formalization-beyond-bethe @ 325cda6, Lean v4.30.0, Mathlib c5ea003). The vendored copy is the Lean Pool port (`LeanPool/lean-pool`): 389 of the 393 `LeanPool/` files match lean-pool @ 8fdef0c (the v4.36.0 bump); 3 files carry rc3 back-ports | **neither copied nor required**: no compared statement uses it, see §3 |
| `LeanPool/BeyondBethe/Complexitylib/` | 346 | 346 | third-party (dependency of the registered 000006) | SamuelSchlesinger/complexitylib (b673821 upstream), Lean Pool port | **neither copied nor required**: no compared statement uses it, see §3 |
| `OAI/` | 186 | 186 | (c) third-party, not found on Palomar | OpenAI `openai-math` sources (Apache-2.0, `audit/vendor-licenses/openai-math-LICENSE.txt`); compatibility edits recorded in the release. Registry search (titles/abstracts: k-median, perfect-matching count, OpenAI) found no entry with this code | not copied; 94 modules (and one list of imports) in the closure are required from the separate port jtraverso/openai-math-lean435 (§3); the other 91 are not needed |

`lean-pool`/`LeanPool` is the third-party aggregation `LeanPool/lean-pool` (Apache-2.0, per-project
copyright; NOTICE in `audit/vendor-licenses/LeanPool-NOTICE.txt`). It is not itself a Palomar
entry; the two modules of it used here (`MaxFlowMinCut`, `BeyondBethe`) are both registered
elsewhere (dross; Anari's 000006).

Paper I (PALOMAR-2026-12-10-000054, `ThetaLib`) and Paper III (jtraverso/psd-powered-images @
a4b5512, registered as PALOMAR-2026-12-13-000018): no vendored copies in the Paper IV tree. The signature scan of the
2,947 declarations of the first version against Paper I, Paper III, Poisson, Edmonds/Paper II,
chordal classes, dross, Baranyai and Gale–Hoffman found only trivial coincidences of short binder
lists (`(G : SimpleGraph V) (S : Finset V) : Prop`, etc.), except the case of §2.1. The scan of the
declarations added in this version against Papers I–III, Poisson, Edmonds, chordal classes, dross
and Baranyai found none.

## 2. Shipped library

`PSDBlockAllocation/` = **442 modules**: 439 of the release (430 top-level + `UnifiedPSD.lean` +
8 `UnifiedPSD/*`) under the module prefix `PSDBlockAllocation.` (declaration names unchanged,
namespace `UnifiedPSD`), and 3 written for this package: `AlgorithmStatements` (drops the block
assignment from the output of the optimizer and lists the squares of the book oracle),
`BookFormulaStatement` (formula (3.3) with the leaves and the two residual directions in printed
order), `CompactLawStatement` (the computed tables with local laws indexed by matchings with at
most two edges).

Header-only port (script `scripts/port_module_system.py`, record `scripts/PORT-RECORD.json` with the source SHA-256
and the SHA-256 of every unchanged body): copyright block of the author, `module`,
`public import` of the renamed imports (local modules get the `PSDBlockAllocation.` prefix,
`ChordalDirac` becomes `GraphClassesLib.Erdos81PaperIIContrib.Chordal`, `Poisson.*`,
`MatchingPolytope.*`, `LeanPool.MaxFlowMinCut`, `BaranyaiLib.IntegralFlow`, `OAI.*`, `Mathlib.*` and `Lean.*`
unchanged), `@[expose] public section` after the module docstring. Leading comments (Certo
provenance blocks) are kept. Everything after the import block is byte-identical (LF line
endings), with the exceptions below.

### 2.1 Content changes beyond headers

* `GraphPoissonThinning`: the definition `retentionWeight` and the theorems
  `retentionWeight_nonneg`, `retention_transform`, `retention_normalized`, `marker_product`,
  `retention_marginal` were a re-proof of `Poisson/Spec.lean` + `Poisson/Transport.lean` of the
  registered poisson-matchings entry (identical signatures). They are deleted; the module
  imports `Poisson.Transport` and opens `PoissonRoute`, whose declarations it uses unchanged.
  The rest of the module is unchanged.
* `ComputableBlockSchedule`: the call of `computeSchedule` in `scheduleFromGraph` names its
  implicit arguments, `(G := G) (S := S)`.
* `HouseCoordinateMaximum` (header only): extra `public import Mathlib.Analysis.Matrix.PosDef`.

* `BinaryPathFlow`: `equal_computes` is no longer `private` (a private declaration cannot occur
  in the exposed body of a public definition).
* `RationalExpressionMachine`, `RationalOracleMachine`, `BookPairGraphMachine`,
  `MaterializedScalingFlow`: trimmed, see §3.

The changes other than the trims are needed by the module system and change no statement. The
copyright block is the author's, except in the seven modules of §3 that repeat or adapt
openai/math code, whose headers name the upstream files.

## 3. The algorithmic part (Proposition 3.2, Theorem 3.4, computed rational laws)

The 153 modules left out of the first version of this package import `LeanPool.BeyondBethe.*`
and/or `OAI.*`.

**Beyond Bethe is not needed.** Only 11 of them use its declarations: a second version of the book
oracle, in the machine model `Complexity.FP` of complexitylib, and the comparison machine
`residualFlag`. The proof of Theorem 3.4 uses the stack machines of the OAI modules, whose time
bounds are in Mathlib's `Turing.TM2ComputableInPolyTime`. Hence:

| Module | Treatment |
|---|---|
| `FiniteScanMachine`, `ContextScanMachine`, `BookPairBinaryMachine`, `BookPairMachineCorrectness`, `BookPairGlobalMachine`, `BookPairInputMachine`, `MachineResidualScan` | omitted |
| `RationalExpressionMachine` | trimmed to the expressions `Expr` and their value `eval` |
| `RationalOracleMachine` | trimmed: `triangleProgram`, `pairProgram` and their theorems removed |
| `BookPairGraphMachine` | trimmed to the reindexing lemmas and `bookCoordinateEquiv`; `squaredOutput`, `RealizesBookOutput`, `bookProgram_graph_realized`, `bookCoefficients`, `encodedEquiv`, `encoded_first`, `encoded_second`, `bookProgram_graph_polytime` removed |
| `MaterializedScalingFlow` | trimmed: `residualFlag`, `residualFlag_mem_FP`, `residualFlag_correct` removed |
| `PaperIV` (import-only root), `RationalComputedLawExamples`, `RationalComputedSharpExamples`, `ConcreteGraphOptimizerExamples` (`#eval` tests) | root omitted; tests in `checks/` |
| the other 138 | ported, header only, except for the changes of §2.1 |

**What the omission costs.** The release's coverage map
(`02_validation/MANUSCRIPT-COVERAGE.md`) cites the audits `BookPairMachineAudit`,
`BookPairGraphMachineAudit` and `BookPairInputMachineAudit` for the last sentence of Proposition
3.2 (polynomial bit time of the book oracle); their endpoints are in the omitted modules. This
package proves that sentence by `exists_polynomialTime_book_oracle`, from `BinaryBookPadded` of the
release, in Mathlib's machine model. The endpoints `residualFlag_mem_FP`, `residualFlag_correct`
and those of `MachineResidualScan` are audited in the release and not included; the map ties them
to no statement of the paper.

**OAI.** `openai/math` is third-party code (OpenAI, Apache-2.0), public, not a Palomar entry. The
94 upstream modules in the closure are ported in the separate repository
`jtraverso/openai-math-lean435` and required. A separate repository keeps their authorship,
license and list of modifications apart from the author's code, and lets other packages require
the same port. All 94 were compared with openai/math @
`d8a83e95f2784780115951f4e26343f0de305676`: 87 are identical to the upstream blob after undoing the
import changes of the release, and 7 differ only in imports and blank lines. A search of the titles
and abstracts of the registry for k-median found no entry; copies inside other packages cannot be
excluded that way.

**Code adapted from openai/math inside this package.** A line comparison of every shipped module
with the OAI tree of the release found seven modules of the release that repeat or adapt
declarations of openai/math; no other module shares more than a few scattered lines.

| Module | Upstream file | Header in this package |
|---|---|---|
| `BinaryRecursiveEval` | `Computability/MatchingCount/RecursiveEval.lean` (same definitions and proofs, other namespace and imports) | upstream attribution only, no author's copyright |
| `BinaryRecursiveInvariant` | `Computability/MatchingCount/RecursiveBounds.lean` (same) | upstream attribution only, no author's copyright |
| `OracleEllipsoid` | `Combinatorics/KMedianRecovery/Recovery/{State,IterationBlocks,InitialState}.lean`, with the row scan replaced by a separation program | upstream attribution; the author's copyright on the modifications |
| `OracleEllipsoidHeight` | `Combinatorics/KMedianRecovery/Recovery/{Grid,VectorHeight}.lean` | same |
| `BinaryOddMincut` | `Computability/MatchingCount/OddMincut.lean`, with the scaling minimum cut | same |
| `BinaryTerminalMincut` | `Computability/MatchingCount/TerminalMincut.lean`, with the scaling minimum cut | same |
| `PairMatrixBridge` | `Combinatorics/PerfectMatching/CompletePairs.lean` (some proofs, generalized) | same |

The same comparison with the Beyond Bethe and Complexitylib trees found only scattered common
lines (tactic calls and standard notation).

## 4. Dependencies of the package (lake `require`, git + rev, no `subDir`)

| Package | Repository | Revision | Palomar |
|---|---|---|---|
| `mathlib` | leanprover-community/mathlib4 | `c55e6e786f49471c72fbddbec5415808896aec1e` | — |
| `poisson_matching` | jtraverso/poisson-matchings | `22d24d9d7cb1bf958e27960e29a49b83fd3ca444` | 2026-12-11-000022 version 2 |
| `edmonds_matching_polytope` | jtraverso/edmonds-matching-polytope | `94dd85abf873f58861bb0ab5bd24a83079c7a149` | via 2026-12-10-000051 |
| `chordal_classes` | jtraverso/chordal-split-threshold-graphs | `ed65dcdc7339767d3e8e412420abbf54eae65ddb` | 2026-10-18-000006 |
| `dross` | jtraverso/dross-fractional-triangle-decomposition | `7720b7b591e606d5a56f1d935d8be650dcbf6c6f` | 2026-10-15-000008 |
| `baranyai_factorization` | jtraverso/baranyai-theorem | `0ff6d6f4005b0b68114e0b99e6d342742918b629` | 2026-11-06-000003 |
| `openai_math_lean435` | jtraverso/openai-math-lean435 | `e68f684a8f4ee7429f8f74cdef28595029331a07` | not registered (third-party port) |

All have their `lakefile.toml` at the repository root. Several of them declare root modules
`Challenge`/`Solution`; this package uses the unique names `PSDBlockAllocationChallenge` /
`PSDBlockAllocationSolution`.
