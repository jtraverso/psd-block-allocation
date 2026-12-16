# Deduplication report — Paper IV Preprint 1.0.1 package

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
| top level (`*.lean`, without `UnifiedPSD.lean`, `ChordalDirac.lean`) | 500 | 443 (incl. the root `PaperIV`) | (a) author's Paper IV code | author's own (Certo-generated identity modules `HouseWeightedSos`, `C5FourEdge`, `C5FullSupport` included) | 288 shipped (see §2); 2 runtime tests (`RationalEffectiveDescentExamples`, `RationalScheduledExamples`: `#eval` over private helpers, no theorems) kept as `checks/*.lean.txt`; 153 not shipped (algorithmic part, depends on the blocked libraries of §3); 58 outside the closure (audit/diagnostic tools, `#check` probes: `ApiProbe`, `SeriesProbe`, `CheckLocalClock`, `CheckRationalComplexity`, `*Audit`, `PaperIV*Tools`, `PaperIVFinalAudit`, …) omitted |
| `UnifiedPSD/` + `UnifiedPSD.lean` | 9 | 9 | (a) author's Paper IV code | author's own | all shipped |
| `ChordalDirac.lean` | 1 | 1 | (b) registered | byte-identical (modulo the module header) to `GraphClassesLib/Erdos81PaperIIContrib/Chordal.lean` of **jtraverso/chordal-split-threshold-graphs @ ed65dcd** (PALOMAR-2026-10-18-000006); it is the LeanPool `Erdos81PaperIIContrib/Chordal.lean` supplier named in `audit/CHORDAL-SOURCE-PROVENANCE.md` | removed; `require chordal_classes` @ `ed65dcdc7339767d3e8e412420abbf54eae65ddb`; `ChordalSeparators` imports `GraphClassesLib.Erdos81PaperIIContrib.Chordal` |
| `Poisson/` | 32 | 32 | (b) registered | earlier copy of **jtraverso/poisson-matchings** (PALOMAR-2026-12-11-000022, v1 @ 05dce6a, `project_path: formalization`): all 345 declarations exist with the same names in the registered sources (336 identical first lines; the registered version moved `inclusionMass`, `transform`, `compatibleWeight`, `pairCompatible`, … into `Poisson.Spec`, same namespace `PoissonMatching`/`PoissonRoute`) | removed; `require poisson_matching` @ `22d24d9d7cb1bf958e27960e29a49b83fd3ca444` = 05dce6a plus a root `lakefile.toml` with `srcDir = "formalization"` (Lean sources byte-identical; submitted as version 2 of 000022), **no `subDir`** |
| `MatchingPolytope/` | 12 | 12 | (b) registered | **jtraverso/edmonds-matching-polytope @ 94dd85a**, the commit required by the registered Paper II entry PALOMAR-2026-12-10-000051 (`palomar/paper-ii-1.0`); 8 files byte-identical, 4 (`PSDConsequences`, `PSDEdmonds`, `PSDMatrix`, `PSDPowers`) differ only in `omit … in` lines, `let`/`letI`, a `simp` lemma list and an unused-variable underscore — same declarations. The registered Edmonds entry (PALOMAR-2026-10-28-000010 @ 6198b83) has the first 7 files. | removed; `require edmonds_matching_polytope` @ `94dd85abf873f58861bb0ab5bd24a83079c7a149` (as in Paper II) |
| `LeanPool/MaxFlowMinCut.lean` | 1 | 1 | (b) registered | byte-identical (trailing newline) to `LeanPool/MaxFlowMinCut.lean` of **jtraverso/dross-fractional-triangle-decomposition @ 7720b7b** (PALOMAR-2026-10-15-000008) | removed; `require dross` @ `7720b7b591e606d5a56f1d935d8be650dcbf6c6f` |
| `BaranyaiLib/IntegralFlow.lean` | 1 | 1 | (b) registered | byte-identical (trailing newline) to **jtraverso/baranyai-theorem @ 0ff6d6f** (PALOMAR-2026-11-06-000003) | removed; `require baranyai_factorization` @ `0ff6d6f4005b0b68114e0b99e6d342742918b629` |
| `GaleHoffmanLib/` | 2 | 2 | (b) registered | byte-identical (trailing newline) to **jtraverso/gale-hoffman-feasibility @ fa52c29** (PALOMAR-2026-11-06-000015) | removed; only the `PaperIV` root imports it (no shipped module needs it), so no `require` |
| `LeanPool/BeyondBethe/BeyondBethe/` | 46 | 46 | (b) registered, third-party | Nima Anari's *Beyond Bethe* permanent approximation, **registered as PALOMAR-2026-08-29-000006** (nimaanari/formalization-beyond-bethe @ 325cda6, Lean v4.30.0, Mathlib c5ea003). The vendored copy is the Lean Pool port (`LeanPool/lean-pool`): 389 of the 393 `LeanPool/` files match lean-pool @ 8fdef0c (the v4.36.0 bump); 3 files carry rc3 back-ports | **not shipped — blocker, see §3** |
| `LeanPool/BeyondBethe/Complexitylib/` | 346 | 346 | third-party (dependency of the registered 000006) | SamuelSchlesinger/complexitylib (b673821 upstream), Lean Pool port | **not shipped — blocker, see §3** |
| `OAI/` | 186 | 186 | (c) third-party, not found on Palomar | OpenAI `openai-math` sources (Apache-2.0, `audit/vendor-licenses/openai-math-LICENSE.txt`); compatibility edits recorded in the release. Registry search (titles/abstracts: k-median, perfect-matching count, OpenAI) found no entry with this code | **not shipped** (used only by the algorithmic part, §3) |

`lean-pool`/`LeanPool` is the third-party aggregation `LeanPool/lean-pool` (Apache-2.0, per-project
copyright; NOTICE in `audit/vendor-licenses/LeanPool-NOTICE.txt`). It is not itself a Palomar
entry; the two modules of it used here (`MaxFlowMinCut`, `BeyondBethe`) are both registered
elsewhere (dross; Anari's 000006).

Paper I (PALOMAR-2026-12-10-000054, `ThetaLib`) and Paper III (jtraverso/psd-powered-images @
a4b5512, registered as PALOMAR-2026-12-13-000018): no vendored copies in the Paper IV tree. The signature scan of the 2,947
shipped declarations against Paper I, Paper III, Poisson, Edmonds/Paper II, chordal classes,
dross, Baranyai and Gale–Hoffman found only trivial coincidences of short binder lists
(`(G : SimpleGraph V) (S : Finset V) : Prop`, etc.), except the case of §2.1.

## 2. Shipped library

`PSDBlockAllocation/` = **297 modules** (288 top-level + `UnifiedPSD.lean` + 8 `UnifiedPSD/*`),
the part of the `PaperIV` closure that does not depend on `LeanPool.BeyondBethe` or `OAI`, under
the module prefix `PSDBlockAllocation.` (declaration names unchanged, namespace `UnifiedPSD`).

Header-only port (script `scripts/port_module_system.py`, record `scripts/PORT-RECORD.json` with the source SHA-256
and the SHA-256 of every unchanged body): copyright block of the author, `module`,
`public import` of the renamed imports (local modules get the `PSDBlockAllocation.` prefix,
`ChordalDirac` becomes `GraphClassesLib.Erdos81PaperIIContrib.Chordal`, `Poisson.*`,
`MatchingPolytope.*`, `LeanPool.MaxFlowMinCut`, `BaranyaiLib.IntegralFlow`, `Mathlib.*` and `Lean.*`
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

Both are needed by the module system and change no statement.

## 3. Blocker: the algorithmic part (Theorem 3.4 and the computed rational laws)

153 author modules of the closure (the binary Turing-machine optimizer `BinaryGraphOptimizer`,
`ConcreteGraphOptimizer`, the `Binary*`, `Materialized*`, `Oracle*`, `RationalComputed*`,
`WeightedPerfect*` families; full list in
`scripts/NOT-SHIPPED.txt`) import `LeanPool.BeyondBethe.*` (machine rational arithmetic,
ellipsoid method, `Complexitylib` Turing machines) and/or `OAI.*`.

* `BeyondBethe` is registered (PALOMAR-2026-08-29-000006), so it cannot be vendored, and it
  cannot be required either: the registered repository is on Lean v4.30.0 / Mathlib c5ea003 with
  module names `BeyondBethe.*`, and depends on complexitylib; the Lean Pool port used by Paper IV
  exists upstream only at v4.36.0 (lean-pool @ 8fdef0c; 3 files differ from the rc3 back-port),
  and lean-pool also defines a second `LeanPool.MaxFlowMinCut` that would clash with dross.
* Options: (i) keep Theorem 3.4 (polynomial-time binary optimizer) and the computed-law results
  out of this Palomar package (current choice; they remain in the release, prose + source);
  (ii) ask Lean Pool for an rc3-compatible commit/branch of `LeanPool/BeyondBethe` (or publish a
  tagged fork of lean-pool at rc3 containing only the back-port) and require it at that commit,
  with `OAI` vendored as declared third-party code (Apache-2.0) — still to be checked against the
  registry by the operator, and the `LeanPool.MaxFlowMinCut` module clash must be avoided (only
  possible if the fork drops that file); (iii) port the package to v4.36.0 together with all the
  registered dependencies (not available).

## 4. Dependencies of the package (lake `require`, git + rev, no `subDir`)

| Package | Repository | Revision | Palomar |
|---|---|---|---|
| `mathlib` | leanprover-community/mathlib4 | `c55e6e786f49471c72fbddbec5415808896aec1e` | — |
| `poisson_matching` | jtraverso/poisson-matchings | `22d24d9d7cb1bf958e27960e29a49b83fd3ca444` | 000022 (v2 submitted) |
| `edmonds_matching_polytope` | jtraverso/edmonds-matching-polytope | `94dd85abf873f58861bb0ab5bd24a83079c7a149` | via 2026-12-10-000051 |
| `chordal_classes` | jtraverso/chordal-split-threshold-graphs | `ed65dcdc7339767d3e8e412420abbf54eae65ddb` | 2026-10-18-000006 |
| `dross` | jtraverso/dross-fractional-triangle-decomposition | `7720b7b591e606d5a56f1d935d8be650dcbf6c6f` | 2026-10-15-000008 |
| `baranyai_factorization` | jtraverso/baranyai-theorem | `0ff6d6f4005b0b68114e0b99e6d342742918b629` | 2026-11-06-000003 |

All have their `lakefile.toml` at the repository root. Several of them declare root modules
`Challenge`/`Solution`; this package uses the unique names `PSDBlockAllocationChallenge` /
`PSDBlockAllocationSolution`.
