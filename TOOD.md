# LeanHaar tensor-power foundations cleanup

Updated: 2026-10-02.

**Current API, 2026-12-02:** `Moment.lean` defines the single matrix-valued
`momentOp k μ`; its Haar specialization is `momentOp k (haarProb d)`.
`Haar.lean` contains the Mathlib-only measure and unitary-density foundation.
Circuits use local products of `momentOp`; the old abstract averaging layer is retired.
The abstract layer uses Mathlib’s `TensorPower`, the single permutation
representation `permOp`, and Mathlib’s partition cardinality for cycle counts.
The matrix channel interface and the corresponding paper listings are synchronized;
MagicMonotone and the external brickwork application remain deferred.
The dated checklist below is historical. See [DefsSummary](DefsSummary.md) and
[ModuleMap](docs/ModuleMap.md) for the current definitions and module ownership.

`TensorPower.lean` owns the tensor space, its permutation and diagonal actions,
their images, and their elementary computation rules. Its six active definitions
and five elementary lemmas form one mathematical API. The former `Defs.lean` and
`ActionLemmas.lean` have been replaced by this module.

## Completed

- [x] Combine the definitions and their elementary API in `TensorPower.lean`,
  grouping each action with its computation rules and image. Preserve declaration
  names, statements, definition/proof bodies, and attributes.
- [x] Update all ten consumers to import `LeanHaar.TensorPower`.
- [x] Keep the substantive commutation results in `Commutation.lean`, the double
  commutant theorem in `DCT.lean`, and Haar averaging in `Haar.lean`.
- [x] Remove nine redundant or unused helper lemmas after auditing their consumers.
- [x] Keep `diagAction` as the underlying tensor-power construction. Preserve
  `diagActionUnits`, `glAction`, `unitaryAction`, and their conversion lemmas in
  the commented future-API section of `TensorPower.lean`.
- [x] Rewrite both unitary cancellation proofs in `Haar.lean` using
  `diagAction_comp`, matrix unitarity, `endOf_one`, and `map_one` directly.
- [x] Keep the unitary-group import in `Haar.lean`; the tensor-power foundation
  does not directly import the GL/unitary wrapper modules.
- [x] Correct the comments about degree-k homogeneity, the current polynomial
  proof's use of all endomorphisms, and the optional wrappers' return type.
- [x] Check the core and application endpoint axiom reports during the earlier
  lemma cleanup; dependencies were unchanged.
- [x] Rebuild all 34 current modules in the then-current core/application tree,
  after combining the two foundation modules.

- [x] Consolidate `tensorBasis`/`tensorBasis'` and `toEndMatrix`/`toEndMatrix'`
  into the single public coordinate API in `TensorPower/Matrix.lean`, preserving
  names, types, and coordinate conventions for the unprimed declarations.
- [x] Replace `SmallDim.lean` with `PermutationCentralizer.lean`. Its polynomial
  proof works for every `d` and `k` and does not import the double-centralizer proof.
- [x] Make `pairCount` and polynomial/orbit bookkeeping private, extract the
  simultaneous-orbit classification as `pairCount_eq_iff_exists_perm`, and use
  Mathlib's linear-functional separation theorem directly.
- [x] Put the canonical `double_centralizer_permImage` in `DCT.lean` and move
  the hard-inclusion assembly into `SchurWeyl.lean`; remove `DirectProof.lean` and
  the obsolete `_small`/primed theorem aliases.
- [x] Import tensor coordinates directly from Haar and Weingarten; document each
  module's mathematical role rather than a historical proof strategy.

- [x] Rebuild all 34 core and example modules after the coordinate/polynomial
  cleanup. Check all local imports and confirm the four centralizer/duality
  endpoint axiom reports remain `[propext, Classical.choice, Quot.sound]`.

- [x] Keep `permOp` beside `permAction` in `TensorPower.lean`, as the underlying
  endomorphism used by core and example formulas. Use `permOp d σ⁻¹` directly
  for adjoints; the redundant `permDual` definition and its alias-specific helpers are removed.
- [x] Keep `permRep`, `PermModule`, and the range/span proof private
  to `DCT.lean`, where they support Maschke and density. Derive `permRep` from
  `permAction` using Mathlib's standard conversion and remove `permMonoidHom`.
  No separate representation module is needed.
- [x] Use `Representation.asAlgebraHom` directly in DCT; remove `permAlgHom`,
  its forwarding lemma, and the one-use range-membership wrapper.
- [x] Reuse `List.Perm.idxBij` for the index bijection in `PermutationCentralizer`,
  preserving `pairCount` and the public centralizer statement.
- [x] Remove the unused `centralizer_to_endModule`; make the remaining DCT
  conversion private and turn semisimplicity/density proof definitions into
  private theorems with explicit result types. Keep explicit module-instance
  choices where needed and localize the two DCT-specific instances.
- [x] Move the reusable `tensV_module_finite` instance beside `tensorBasis` in
  `TensorPower/Matrix.lean`, retaining its name and global availability.

- [x] Rebuild all 34 core and example modules after the permutation/DCT cleanup,
  with no warnings. Confirm the five centralizer/duality/Weingarten endpoint axiom
  reports match the baseline and no local imports or removed-definition references
  remain unresolved. Validation uses the working tree, including the pre-existing
  `TensorPowerTraces.lean` fix, which this cleanup leaves unchanged.

## Module responsibilities

| Module | Purpose |
| --- | --- |
| `TensorPower.lean` | Construct the tensor space and its two actions, including `permOp` and their elementary API. |
| `TensorPower/Matrix.lean` | Standard tensor basis, matrix coordinates, and coordinate formulas for both actions. |
| `PermutationCentralizer.lean` | Polynomial proof that the permutation centralizer lies in the span of tensor powers, for all dimensions. |
| `SchurWeyl.lean` | Assemble the polynomial and double-centralizer arguments into Schur–Weyl duality. |
| `Commutation.lean` | Prove that the actions commute and obtain the centralizer inclusions. |
| `DCT.lean` | Prove the double-commutant theorem, with private group-algebra and density machinery. |
| `Haar.lean` | Construct Haar averaging and prove its properties. |

## Retained API

`TensorPower.lean` exports `TensV`, `permAction`, `permOp`, `diagAction`, `permImage`,
and `diagImage`, together with:

- `permAction_tprod`
- `diagAction_apply`
- `diagAction_tprod`
- `diagAction_comp`
- `diagAction_smul`

Use Mathlib's `map_one` and `map_pow` directly instead of the removed
`diagAction_id` and `diagAction_pow` aliases.

`glAction_toLinearMap`, `unitaryAction_toLinearMap`, and
`unitaryAction_symm_toLinearMap` remain commented out with their associated
wrappers. The active unitary cancellation results remain in `Haar.lean`.

The unused `diagActionUnits_toLinearMap`, `diagActionUnits_symm_toLinearMap`,
`diagActionUnits_apply_tprod`, `glAction_symm_toLinearMap`, `glAction_apply_tprod`,
`unitaryAction_apply_tprod`, and `unitaryAction_symm_apply_tprod` lemmas were also
removed. Introduce wrapper-specific conveniences only when a consumer needs them.

## Shared application infrastructure

The QML cleanup and the workflow for future applications are documented in
[ApplicationCleanupGuide.md](ApplicationCleanupGuide.md).

The core mathematical declarations stay unchanged. Neutral application support lives in
`LeanHaar/SupportingDocs`; generic circuit machinery lives in `LeanHaar/Circuits`. Elementary tensor support is independent of computed
moments. Shared `HaarMoments` contains the generic trace/integral bridge and imports
`Moments/k1Moment` and `Moments/k2Moment` for evaluated matrix averages. Supporting modules never
import QML, ClassicalShadows, or MagicMonotone.

- [x] Keep the `SupportingDocs` directory name and extend it with the shared
  application modules, preserving one copy of each Haar instance.
- [x] Extract swap operators and elementary trace facts below `Moments/k2Moment`; make
  `Moments/k1Moment`, `Moments/k2Moment`, and `Moments/k4Moment` reuse the shared tensor identities.
- [x] Remove the imports of `Moments/k1Moment` and `Moments/k2Moment` from tensor trace support.
  Add explicit moment imports to the applications that use those results.
- [x] Share the arbitrary-operator Hilbert–Schmidt identity and matrix compatibility
  results in `SupportingDocs/TensorPowerBasics` (originally `Vectorization`), using the existing core vectorization.
- [x] Extract the generic rank-one composition results into `SupportingDocs/RankOneCalculus`.
- [x] Move the generic QML trace/integral bridge to shared support; it now lives in
  `SupportingDocs/HaarMoments` (originally `HaarMomentBridge`).
- [x] Move QML `HaarMoments` to `SupportingDocs/HaarMoments` and put its six
  declarations in `SchurWeyl`, preserving the coefficient formulas and proofs.
- [x] Merge `QML/CommutatorTrace` into a commutator-averages section of shared
  `HaarMoments`; keep the algebraic squared-commutator identity private and reuse
  Mathlib for the zero-trace identity. Keep `Swap` independent of Haar integration.
- [x] Reduce `QML/CostFunction` to `cost` and `gradient`. Replace `haarExp`,
  `haarExp₂`, `haarVar`, and `haarVar₂` with explicit integral expressions in
  the cost-moment theorems and Observations 56/57, preserving the nesting order.
- [x] Rebuild all 35 remaining core and application modules without warnings.
  Check in Lean that all six QML moment/observation theorems still inhabit their
  original types with the old wrappers reinstated only in a temporary probe; all
  six use only `propext`, `Classical.choice`, and `Quot.sound`.
- [x] Build all 36 core and example modules without warnings and compare 12
  application endpoint axiom reports against the pre-extraction baseline.

| Shared module | Mathematical purpose |
| --- | --- |
| `TensorPowerBasics` | Permutation and dimension/trace identities; vectorization and matrix compatibility. |
| `Swap` | The two-factor swap operator and its elementary identities and traces. |
| `TensorPowerTraces` | Matrix tensor products, conjugation compatibility, and tensor trace contractions. |
| `RankOneCalculus` | Composition of finite rank-one sums and its kernel form. |
| `HaarInvariance` | Haar invariance, regularity, and integrability used by applications. |
| `HaarMoments` | Trace integrals expressed through the core moment operator; evaluated first and second Haar moments of arbitrary matrices and the squared-commutator trace average, using `Moments/k1Moment` and `Moments/k2Moment`. |
| `TraceContractions` | Trace-pairing contractions on formal tensors of endomorphisms, over an arbitrary field. |
| `DepolarizingChannel` | The isotropic linear map and its explicit inverse/equivalence under the trace-dimension hypotheses. |

Further changes to core definitions, the generic Gram implementation, and
vectorization bundling are deferred. Generic circuit machinery lives in `Circuits`;
application coefficients, sampling conventions and paper equations remain in their applications.

## Classical-shadow application cleanup

- [x] Isolate the local Physlib contribution candidate in `ForPhyslib/POVM.lean`;
  retain the rotated-basis POVM and Born-trace bridge, with no LeanHaar dependencies
  (2026-11-02; not yet upstream).
- [x] Consolidate the application into three files: finite Observation 58 identities
  in `SnapshotEnsemble`, protocol definitions including `haarShadow` in
  `UnitarySnapshots`, and the `k2_moment` → channel → Born/Haar unbiasedness proof
  in `Observation59`. Remove the separate `HaarShadow` module without changing
  its public definition or theorem formulas (2026-11-02).
- [x] Retire the independent Pauli-shadow application and its sole-consumer
  `POVM.unitaryBasis_mats_apply` helper. The Pauli implementation remains in Git
  history; no generic protocol or reconstruction framework replaces it (2026-11-02).

- [x] Prove finite-channel and inverse trace symmetry; remove `hself`, add algebraic
  reconstruction/mean identities, and retain both Observation 58 formulas (2026-11-01).
- [x] Share the POVM/matrix/snapshot conversions and delete their private duplicates;
  remove unused Pauli `DecidableEq` binders (2026-11-01, before the Pauli retirement).
- [x] Replace Haar's local norm-continuity instance with continuity-based proof glue;
  remove redundant `NeZero` binders and keep the coordinate contraction private (2026-11-01).
- [x] Remove the provisional generic reconstruction layer. Prove Haar-shadow
  unbiasedness directly from Observation59 and Physlib Born normalization, retaining
  the named Haar/Pauli estimators and their correctness results at that stage
  (2026-10-31; the Pauli scope was retired on 2026-11-02).
- [x] Inline the two tensor-moment sums while retaining both Observation 58 identities
  under their original names and hypotheses (2026-10-29).
- [x] Inline `unitarySnapshotMoment` in Observation59, preserving its theorem names,
  hypotheses, and formulas (2026-10-29).

- [x] Move `TraceContractions` and `DepolarizingChannel` to `SupportingDocs`,
  under `LinearMap`, preserving their generality and useful bundled structures.
- [x] Build `traceMulLeft` by composing existing Mathlib linear maps.
- [x] Put the finite tensor moments and both Observation 58 identities together in
  `SnapshotEnsemble`; remove the separate `Observation58` module. The two results
  stay distinct because their objects and hypotheses differ.
- [x] Group the physical definitions before elementary laws in `UnitarySnapshots`.
  Move `unitarySnapshotMoment_two` to Observation59 and document its direct use of
  `k2_moment`; the model module no longer imports that computation.
- [x] Remove `trace_diagAction_basisProjector` and
  `trace_swap_comp_diagAction_basisProjector`; their consumer uses shared trace facts.
- [x] Initially remove the one-consumer `measurementChannel_apply` and keep the scalar
  expansion private. The 2026-11-01 finite proofs now share a restored computation rule
  and a public raw square-moment contraction; its algebraic interpretation stays explicit.
- [x] Remove `observableEstimatorVariance`, `IsTraceSelfAdjoint`, and scalar
  `thirdMoment`; expand their original expressions in the retained public theorems.
- [x] Delete the two pair-coordinate helpers and `MomentContraction`. Share the
  identity/swap contraction with independent coefficients in `TensorPowerTraces`;
  Observation59 explicitly invokes its second-moment theorem before contracting.
  Replace the two dimension aliases with direct Mathlib proofs.
- [x] Remove `TraceNotation` and all replacement local `Tr[...]` notation in this
  application and its two extracted support modules; use `LinearMap.trace` directly.
- [x] Audit retained definitions against pinned Mathlib/Physlib. Finite formal
  tensor moments are not duplicates of the Haar conjugation operator `momentOp`.
  Physlib has CPTP/POVM/state infrastructure but no named depolarizing channel at
  revision `d150395878c339df15a7a8d264ec73f352ec88ae`.
- [x] Obtain independent adversarial reviews of the finite and Haar model layouts,
  and re-review the implemented changes for ownership, documentation, and semantics.
- [x] Build all 32 remaining core/application modules without warnings; verify
  seven retained endpoint types, eleven moved-definition equalities, and the seven
  endpoint axiom reports against the original baseline. Core, other applications,
  prototypes, and stashes are unchanged.

At that cleanup stage, the application had three files and ten definitions/structures.
Shared support contained ten modules, and the repository inventory was 121 definitions/
abbreviations/structures and 24 explicit instances; the reorganization below updates it. The helper API was deliberately
reduced at that stage: the scalar expansion was private, the evaluation lemma and two
tensor-trace aliases were removed, and the moment corollary required an Observation59 import.

Separate mathematical follow-ups:

- [ ] Relate the finite tensor-of-endomorphisms model to the continuous Haar model;
  Observation59 currently uses its own entrywise argument.
- [ ] Connect the algebraic measurement map to Physlib's existing `CPTPMap`/POVM
  interfaces under appropriate physical hypotheses. Use the existing identity,
  replacement, and mixture constructions; do not duplicate channel infrastructure.
- [ ] Establish probability normalization/positivity and the statistical variance
  interpretation under suitable state and observable assumptions.
- [ ] If needed, extend `haarMeasurementChannel_apply` and its inverse identities
  to `d = 0, 1`, and `haarShadow_unbiased` to `d = 1`; their current proofs assume `d ≥ 2`.

## Repository layout — 2026-10-02

- [x] Remove the old staging prefixes from all Lean source paths/imports. Core lives
  at `LeanHaar/`, evaluated formulas at `Moments/`, support at `SupportingDocs/`,
  and application code at `Applications/`. Rename `Main.lean` to `SchurWeyl.lean`.
- [x] Preserve all core/application theorem bodies and declaration namespaces.
- [x] Delete `HilbertSpace.lean`, `Example.lean`, the original wrapper-based Schur
  example, and both duplicate Pauli-twirling files.
- [x] Preserve the three chosen examples as `UnitaryCommutant`, `PauliTwirling`, and
  `EulerAngleIntegral`, with their mathematical formulas unchanged.
- [x] Move the coefficient notebook to `notebooks/kCoefficients.ipynb`; archive the
  obsolete initial checklist; rename the dependency report to `Applications-dependencies.md`.
- [x] Replace the template README with the module map and import migration guide.
- [x] Make plain `lake build` cover all 35 source modules plus the root umbrella;
  the existing CI build inherits this coverage. Physlib emits existing dependency
  linter warnings; the coordinate example has two existing informational suggestions.
- [x] Independently audit stale-file removals, import coverage/cycles, declaration
  counts, and source preservation; compare 17 representative endpoint axiom reports.

Historical inventory at this layout stage: **103 definitions/abbreviations/structures and 14 instances**.
The five deleted files account for the reduction from 121 definitions and 24 instances.
The representation stashes and unrelated working-tree material remain intact.

- [x] Repair the blueprint declarations, statements and dependency graph against the
  current proofs; regenerate all 109 declaration links and require their CI check.
  The PDF and HTML build locally; deployment on GitHub remains to be verified.

## MagicMonotone cleanup — 2026-11-03

- [x] Remove only the redundant pair adapters `ketA` and `ketB`; keep the curried
  `layerAKet`/`layerBKet`, useful gate labels, weights and pair-sum lemmas.
- [x] Use typed lambdas in the two shared rank-one contraction proofs. Preserve
  the paper-facing Equations 14/17 and 22–25, layer definitions and coefficients.
- [x] Clarify that the layer sums act on the vectorized operator space and
  `gateOn` denotes a copy permutation. Explain the Heisenberg composition order.
- [x] At this stage, distinguish the proved single-gate Haar identification from
  the algebraic layer/kernel identities; their Haar interpretation was completed below.
- [x] Complete independent review and a further pass after documentation fixes;
  build the full library, run tests and the umbrella check, preserve seven endpoint
  statements in temporary client checks, and pass the 643-declaration axiom audit.
- [x] Identify both layer sums with two independent embedded two-qubit Haar gates
  and prove the four-gate composition identity (2026-11-04, `HaarLayers`).
  The endpoint handles every global operator and explicitly uses physical `B * A`
  with Heisenberg conjugation; the core fourth-moment theorem supplies the local averages.

## MagicMonotone §9 cleanup — 2026-11-11

Historical step, superseded by the shared circuit route below.

- [x] Replace the specialized tensor-Haar helper and inversion wrapper with
  `integral_vecActOn_tensorUnitary`, for arbitrary local dimensions and copy number.
  Layer A/B specialize it using the existing fourth-moment result.
- [x] Move canonical unitary second countability to `Haar.lean`; remove unused
  `tensorMap_apply` and keep sum bookkeeping private.
- [x] Reuse Mathlib's Kronecker/vectorization identity in `vecActOn_endVec`, keeping
  `vecActOn`, the coordinate convention, and `matrix_vecActOn` unchanged.
- [x] Document the five modules' public entry points. Retain all four-qubit theorem
  statements and the Heisenberg composition order; scalar purity evaluation is separate.

## Shared circuits and review 17 — 2026-11-12

- [x] Place register coordinates, sampled gates, Haar moments and brickwork layers in
  `Circuits`. The four-qubit layer proofs use the general covering-layer formula;
  the application has four modules and retains its paper equations.
- [x] Remove the unused alternate tensor-averaging route and `EuclideanTensor`.
  Keep the physical tensor product used by `localGate`.
- [x] Add only the `sitePerm_const` semantic bridge and `endVec_apply` computation
  rule; simplify private helpers and scope the required recursion overrides.
- [x] Correct proof-route documentation and expose the circuit guide in the README.
- [ ] Add further file splits, mixed-arity layer interfaces or tensor-averaging APIs
  only when a concrete calculation needs them.

## Shared support consolidation — 2026-11-12

- [x] Reduce `SupportingDocs` from ten modules to eight: absorb `Vectorization` into
  `TensorPowerBasics` and `HaarMomentBridge` into `HaarMoments`, preserving all declarations.
- [x] Keep general gate placement, Haar averaging and layer evaluation in `Circuits`;
  retain MagicMonotone’s explicit sums and their proved circuit interpretation.
- [x] Document import migrations and module boundaries without adding wrappers.

## Module boundaries and map — 2026-11-13

- [x] Merge `Circuits/IndependentMoments` into `Circuit` and `Circuits/UnitaryTensor`
  into `LocalGate`, preserving declaration names, statements and proofs.
- [x] Update source/test imports and retire the two separate files. `Circuits` now
  has eight modules; `SupportingDocs` remains at eight.
- [x] Add the [module map](docs/ModuleMap.md), with the role of every module and
  separate diagrams for the core proof, circuit machinery and applications.

## Polynomial proof support — 2026-11-13

- [x] Merge `PolyIndep` into `PermutationCentralizer`, preserving the global public
  theorem `monomial_coeff_zero_of_eval_zero` and its blueprint reference.
- [x] Update imports and the module map; 42 library modules remain.
- [x] Explain concrete uses of the shared Haar trace and rank-one composition results
  in the module map, distinguishing current consumers from further specializations.

## Folder-owned helpers — review 18, 2026-11-13

- [x] Replace SupportingDocs/HaarMoments with the core trace readout API in Haar,
  Moments/TraceMoments and QML/CommutatorMoments, retaining all declaration names.
- [x] Move RankOneCalculus into MagicMonotone and the two elementary endVec lemmas
  beside endVec in Weingarten; preserve statements and proof bodies.
- [x] Keep k1Moment/k2Moment/k4Moment and application theorem bodies unchanged.
  The library now has 43 modules, including six in SupportingDocs.
- [x] Complete build, safety checks and independent implementation reviews.

## Physlib contribution candidates — 2026-11-18

- [x] Defer the optional channel-mixture and depolarizing-channel contribution
  in local stash `future-physlib-cptpmap-2026-11-18` (`9ae6b1cf5bee`).
  Its module and umbrella import are removed; the library has 43 active modules.
- [x] Keep the continuity of `POVM.unitaryBasis` effects in `ForPhyslib/POVM`,
  for any finite index type, and retain the algebraic inverse used by Observation59.
- [ ] Revisit the Physlib channel contribution when a concrete consumer needs a
  bundled CPTP channel. Identifying the Haar channel with `CPTPMap.depolarizing`
  at `p = 1/(d + 1)` remains optional future work.

## Remaining follow-ups

- [ ] Reconsider `diagActionUnits`, `glAction`, and `unitaryAction` only when a
  concrete consumer needs a bundled `LinearEquiv` or repeatedly uses its API.
  Direct cancellation alone does not justify the wrappers.
- [ ] If that need arises, restore the relevant commented definitions and conversion
  lemmas in a focused core module (for example `UnitaryAction.lean`) importing
  `TensorPower.lean`. Keep them derived from `diagAction`.
- [ ] When restoring wrappers, document that they package invertibility; their
  `LinearEquiv` return type does not encode norm preservation. Add only the helper
  lemmas required by actual consumers.
- [ ] Review uses of `unfold diagAction` in downstream proofs and use public
  evaluation/conversion lemmas where that improves stability.
- [ ] Require a concrete consumer before adding future GL/unitary representation
  wrappers; derive them from the existing action. Keep the current `permRep`
  adapter private to DCT until another proof actually needs it.
- [x] Make the default release/CI build cover every supported module: `LeanHaar.*`
  is the library glob, and the root umbrella imports every retained module.

The obsolete initial checklist is archived in [InitialChecklist](docs/history/InitialChecklist.md); its unchecked boxes are historical, not current project status.

### Minimal circuit interface (plan 37)

- [x] Keep four public circuit constructions, using Mathlib products, integrals,
  equivalences and operator transport directly.
- [x] Remove periodic brickwork geometry, protocol, sector calculations and their tests
  from the shared library; keep Magic dependent on the generic covering-layer result.
- [x] Rebuild covering-layer evaluation with configuration entry laws and an equivalence input.
- [x] Refresh DefsSummary, ModuleMap and the circuit guide against the implemented interface.
