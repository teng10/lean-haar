# Definition summary and cleanup status

Updated: 2026-11-18 (43 library modules, three shared support modules and eight circuit modules). Original review: 2026-09-25.

The earlier reorganization inventory recorded **100 active definitions, abbreviations,
and structures**, plus **14 explicit instances**, across 35 modules. These counts
predate the subsequent classical-shadow changes documented below. This includes
private constructions, local instances, and the three retained standalone examples;
it excludes comments and ordinary theorems. The reorganization removed 18 definitions
and 10 instances from five obsolete files. All 32 previously maintained core,
support, moment, and application modules retain their mathematical content.

## Current scope

**Keep the core mathematics and build shared infrastructure for applications.**
Core modules now live directly under `LeanHaar` and `LeanHaar/TensorPower`; moments,
shared support, circuits, and applications live under `Moments`, `SupportingDocs`,
`Circuits`, and `Applications`. Module moves changed imports, not core definitions or proofs.
See [ModuleMap](docs/ModuleMap.md) for the module roles and dependency diagrams,
and [README.md](README.md) for import migrations. The monomial coefficient lemma
formerly in `PolyIndep` now lives beside its proof consumer in `PermutationCentralizer`;
its public global name and statement are unchanged.

- Keep the public `permAction`, `permOp`, and `diagAction` API. `permRep` and
  `PermModule` are private DCT implementation details. The
  separate public representation module remains deferred in its Git stash.
- Reuse the shared matrix and Haar constructions, Mathlib's `Matrix.gram`, and
  the single `endVec` equivalence. Further core redesigns remain deferred.
- Put reusable circuit support in `LeanHaar/Circuits` and neutral application support
  in `LeanHaar/SupportingDocs`.
  Elementary tensor support remains independent of computed moment formulas.
  `Haar` owns the general trace/integral bridge. `Moments/TraceMoments` imports
  `k1Moment` and `k2Moment` to derive matrix and trace corollaries; neither main
  moment file imports it back. QML commutator and MagicMonotone rank-one helpers
  live in their application folders. No core, moment or supporting module imports applications.
- Keep application coefficients, paper-specific circuit vocabulary, and ensemble definitions
  in their applications unless a concrete reuse case warrants extraction.

Completed before this shared-layer extraction: the duplicate tensor bases and
matrix conversions were consolidated in `TensorPower/Matrix`; the polynomial
proof moved to `PermutationCentralizer`; `permOp` moved beside `permAction`; and
DCT adapters became private. `permMonoidHom`, `centralizer_to_endModule`, the
primed coordinate duplicates, and the old `DirectProof`/`SmallDim` modules are
removed. DCT semisimplicity and density proofs are now private theorems.

## Shared support and folder-owned helpers — current

| Module | Current contents and role |
| --- | --- |
| [TensorPower/Swap](LeanHaar/TensorPower/Swap.lean) | The existing `𝔽` definition, swap identities, matrix entries, and traces. It imports no Haar or Weingarten module. |
| [TensorPower/Trace](LeanHaar/TensorPower/Trace.lean) | The existing `conjBy` definition and the tensor trace and contraction formulas. `tensorOp`, `tensorPow` and their entry and composition laws are in `TensorPower/Matrix`, and `actOn_tensorOp` is in `Haar`. |
| [MagicMonotone/RankOneCalculus](LeanHaar/Applications/MagicMonotone/RankOneCalculus.lean) | Generic rank-one sum composition and kernel theorems used by Equation24, under the unchanged `InnerProductSpace` namespace. Summation bookkeeping is private; no new definitions. |
| [SupportingDocs/HaarInvariance](LeanHaar/SupportingDocs/HaarInvariance.lean) | The existing four auxiliary Haar instances, compact-group invariance facts, and integration support. Each instance has one declaration. No new measure is defined. |
| [Moments/TraceMoments](LeanHaar/Moments/TraceMoments.lean) | First and second Haar moments of arbitrary matrices, including `cId`, `cSwap` and the identity/swap and contracted formulas. Uses the existing k1/k2 results; public names remain under `SchurWeyl`. |
| [QML/CommutatorMoments](LeanHaar/Applications/QML/CommutatorMoments.lean) | Inverse-conjugation and averaged squared-commutator calculations used by Observation57. The algebraic commutator identity remains private; public names remain under `SchurWeyl`. |
| [SupportingDocs/TraceContractions](LeanHaar/SupportingDocs/TraceContractions.lean) | Four bundled trace-contraction maps on formal tensors of endomorphisms, with evaluation lemmas, under `LinearMap`. `traceMulLeft` composes existing Mathlib maps. |
| [SupportingDocs/DepolarizingChannel](LeanHaar/SupportingDocs/DepolarizingChannel.lean) | The isotropic linear map, its candidate inverse, and the equivalence with proved inverse laws, under `LinearMap`. Both new support modules require only Mathlib. |

The existing `SupportingDocs` directory retains its name and now has three modules.
The former `TensorPowerBasics`, `Swap` and `TensorPowerTraces` contents are under
`TensorPower/`: `permOp_one` and `permOp_mul` in `TensorPower`, `trace_id_tensV` and the
`tensorOp` family in `TensorPower/Matrix`, and the rest in `TensorPower/Swap` and
`TensorPower/Trace`.
The former `HaarMoments` contents are divided between `Haar`, `Moments/TraceMoments`
and `QML/CommutatorMoments`; `RankOneCalculus` is local to MagicMonotone. The generic
trace-expansion and integral bridge are in `Haar`; `endVec_apply` and
`inner_endVec_endVec` are beside `endVec` in `TensorPower/Vectorization`. The earlier
helper relocation preserved names, statements and proof bodies; old import paths are retired.

These folder-owned helpers keep `k1Moment`, `k2Moment`, `k4Moment`, Observation57
and Equation24 focused on their main results. The main moment files are unchanged;
application theorem bodies are unchanged, with import and documentation adjustments.
`Swap` remains the elementary two-factor theory. QML imports the evaluated trace
formulas through `TraceMoments`; classical shadows imports its required moment
computation explicitly. No new wrapper or mathematical definition is introduced.

Earlier consolidations absorbed `Vectorization` into TensorPowerBasics and
`HaarMomentBridge` into HaarMoments. Their current destinations are recorded above;
the dated validation below concerns that earlier reorganization, not this relocation.

Validation at the reorganization: plain `lake build` checked the 35 retained modules
and the root umbrella, including all three examples. The 32 previously maintained
modules were compared against their original bodies after path substitution.
Representative endpoint axiom reports are compared before and after relocation.
The existing Physlib dependency emits linter warnings; the Euler-angle example
emits two pre-existing tactic suggestions. See [TOOD.md](TOOD.md) for current work
and [Applications-dependencies.md](Applications-dependencies.md) for the module map
and explicitly historical audits.

## Review criteria

“Mathlib standard” here means reusing existing constructions, choosing appropriate
bundled structures, controlling assumptions, and providing clear names and a
coherent API. See Mathlib's [style guide](https://leanprover-community.github.io/contribute/style.html)
and [naming conventions](https://leanprover-community.github.io/contribute/naming.html).
These principles do not require definitions and their basic lemmas to live in
separate files. **Keep** means that a definition earns its place, not necessarily
that it is ready for upstream submission. Existing-API comparisons were made
against this repository's pinned Mathlib source.

## Core algebra

The tables below record the completed Gram-system and vectorization cleanups.
Further changes to core constructions remain deferred.

### TensorPower.lean — 6 definitions

Source: [TensorPower.lean](LeanHaar/TensorPower.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `TensV` | Tensor power of `ℂᵈ`. | **Keep.** Generalizing beyond this concrete tensor space is later work. |
| `permAction` | Tensor-factor permutations as a monoid homomorphism into linear equivalences. | **Keep as the underlying action.** Its bundled laws supply the operator identities. |
| `permOp` | Underlying linear endomorphism of `permAction`. | **Keep as the public operator interface.** It is derived directly from `permAction`; a public representation wrapper is unnecessary for current applications. |
| `permImage` | Set of permutation operators. | **Keep.** Used in span and centralizer statements. |
| `diagAction` | Sends an endomorphism to its tensor power, as a monoid homomorphism. | **Keep.** This construction is generally not additive in the input endomorphism. |
| `diagImage` | Set of tensor powers of endomorphisms. | **Keep.** It ranges over all endomorphisms, as required by the polynomial proof. |

`diagActionUnits`, `glAction`, `unitaryAction`, and their conversion lemmas remain
commented out. Restore a wrapper only if a concrete consumer needs its additional
structure; the current application extraction introduces none.

### DCT.lean — 3 private definitions

Source: [DCT.lean](LeanHaar/DCT.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `permRep` | Permutation representation derived from `permAction` through Mathlib's standard conversion. | **Keep private.** Required by the Maschke/density proof. |
| `PermModule` | Group-algebra module associated with `permRep`. | **Keep private.** Uses `Representation.asModule`. |
| `doubleCentralizerToEndEndModule` | Converts a double-centralizer element into an endomorphism over the endomorphism ring. | **Keep private.** Serves the DCT proof. |

`permModule_isSemisimple` and `permModule_toModuleEnd_surjective` are private
theorems, not definitions. `permMonoidHom` and `centralizer_to_endModule` were
removed. Both DCT-specific instances are local; the reusable finite-dimensionality
instance lives beside the tensor basis.
The `permAlgHom` shorthand and its forwarding/membership helpers are removed;
the proof uses `(permRep d k).asAlgebraHom` directly. `permRep` forgets the
explicit inverse data supplied by `permAction` to use Mathlib’s representation/module API.

### TensorPower/Matrix.lean — 4 definitions

Source: [TensorPower/Matrix.lean](LeanHaar/TensorPower/Matrix.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `tensorBasis` | Standard tensor-product basis. | **Keep the single canonical basis.** The primed duplicate is removed. |
| `toEndMatrix` | Linear equivalence giving matrix coordinates in that basis. | **Keep the current equivalence and conventions.** An algebra-equivalence redesign is deferred; application compatibility facts live in shared support. |
| `tensorOp` | Tensor product of a family of matrix operators. | **Keep.** Varying tensor factors are useful; the definition and its implementation remain unchanged. |
| `tensorPow` | Constant-family specialization of `tensorOp`. | **Keep as the existing matrix-facing specialization.** `diagAction_eq_tensorPow` already supplies the bridge; no core change or new wrapper is needed. Further simplification is optional. |

### PermutationCentralizer.lean — 1 private definition

Source: [PermutationCentralizer.lean](LeanHaar/PermutationCentralizer.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `pairCount` | Joint multiplicities of index pairs as finitely supported exponents. | **Keep private**, with the polynomial/orbit bookkeeping. The proof works for all dimensions. |

### TensorPower/Vectorization.lean — 1 definition

Source: [TensorPower/Vectorization.lean](LeanHaar/TensorPower/Vectorization.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `endVec` | Linear equivalence from tensor-power endomorphisms to their matrix entries in Euclidean space. | **Keep one shared vectorization.** Its inverse, injectivity and surjectivity are used by the circuit API; `endVec O` preserves the existing row–column convention. |

The separate `endVecEquiv` and its application bridge are removed. Use `endVec.symm`
for the inverse and Mathlib's `map_sum`/`map_smul` for linearity, replacing the
specialized `endVec_sum`/`endVec_smul` lemmas.

### Weingarten.lean — 0 definitions

Source: [Weingarten.lean](LeanHaar/Weingarten.lean).

Proves Gram-system solvability and the permutation trace bridge using shared vectorization.

`permDual` was removed: write `permOp d σ⁻¹` directly. The adjoint identity remains
`permOp_inv_eq_conjTranspose`; identity, swap and composition calculations use the
existing permutation laws.

### WeingartenInverse.lean — 1 definition

Source: [WeingartenInverse.lean](LeanHaar/WeingartenInverse.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `weingartenGram` | Trace-pairing Gram matrix of permutation operators. | **Keep.** It is the matrix whose inverse gives the Weingarten coefficients, it is printed in the paper, and it is used by moment formulas and circuit calculations. |

The optional `weingartenVec` wrapper is removed. Operator statements use the trace
pairing directly; vectorized application formulas use `inner` with `endVec`.
The existing public theorem name `K4.weingartenVec_eq_sum_coeff` is retained to avoid an unrelated rename.

Removed in the 2026-11-25 cleanup, with what replaces each:

| Removed | Replacement |
| --- | --- |
| `gramMatrix` | Mathlib's `Matrix.gram ℂ` (equal by `rfl`). |
| `gramVec`, `gramSolutionSet` and the abstract Gram-system theorems | Not needed: `Matrix.det_gram_ne_zero_iff_linearIndependent` gives invertibility and `weingarten_solution_iff` does the inverse-matrix step directly. |
| `matrixEntriesEquiv` | `(LinearEquiv.curry ℂ ℂ _ _).symm`, inlined into `endVec`. |
| `endVecₗ` | `endVec.toLinearMap`; consumers use `map_sum` and `map_smul`. |
| `weingartenGramNat` | `weingartenGram_eq_card` and the complex-valued `weingartenGram_apply_self`. |
| `weingartenSolutionSet` | The system itself: the left side of `weingarten_solution_iff` and the predicate under `∃!` in `weingarten_solution_unique`. |

The current `endVec` uses a different coordinate ordering from Mathlib's
`Matrix.vec`. A direct substitution would change conventions; transpose/reindexing
must be accounted for.

## Haar and shared application definitions

### Haar.lean — 5 definitions

Source: [Haar.lean](LeanHaar/Haar.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `haarProb` | Haar measure normalized to mass one. | **Keep.** In the pinned Mathlib, `Measure.haar` has an arbitrary normalization, so this definition has a real purpose. |
| `endOf` | A matrix regarded as an endomorphism. | **Keep unchanged in core.** It is exactly `Matrix.toLin'`; replacement is deferred. |
| `actOn` | Conjugates an operator by the tensor power of a unitary. | **Keep.** This is a meaningful operation. A more descriptive name and linearity in the operator would improve the public API; restoring `unitaryAction` is not required. |
| `momentMatrix` | Entrywise integral defining the Haar-averaged matrix. | **Keep unchanged for now.** Making it private behind a public integral formula is a deferred core proposal. |
| `momentOp` | Haar twirling applied to an operator. | **Keep as the principal public moment operator.** Uses an ordinary function with the same entrywise-integral implementation; current consumers do not require bundled linearity. |

### TensorPower/Trace.lean — 1 definition

Source: [TensorPower/Trace.lean](LeanHaar/TensorPower/Trace.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `conjBy` | Matrix conjugation `U M U†`. | **Keep the shared conjugation interface for now.** An existing bundled conjugation API is a possible later application-level simplification, not part of this extraction. |

`matrixOf` and its duplicate round-trip/composition lemmas are removed. Use
Mathlib's `LinearMap.toMatrix'` and its existing conversion laws directly; the
substantive tensor and trace identities remain.

### TensorPower/Swap.lean — 1 definition

Source: [TensorPower/Swap.lean](LeanHaar/TensorPower/Swap.lean).

| Definition | Meaning | Current assessment |
| --- | --- | --- |
| `𝔽` | Swap operator on the two-factor tensor power. | **Keep the shared operator.** It was extracted from `Moments/k2Moment` without changing its name or definition. A searchable namespaced name such as `swapOp`, with scoped notation, remains optional later work. |

### Moments/TraceMoments.lean — 2 definitions

Source: [TraceMoments.lean](LeanHaar/Moments/TraceMoments.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `cId` | Identity coefficient in the second moment of `M ⊗ M`. | **Keep with the matrix-moment corollaries**, under `SchurWeyl`. The formula is unchanged; a more descriptive name remains optional. |
| `cSwap` | Corresponding swap coefficient. | **Same assessment.** Both depend on the input matrix and are not universal Weingarten values; the second-moment theorems retain their dimension assumptions. |

### SupportingDocs/TraceContractions.lean — 4 definitions

Source: [TraceContractions.lean](LeanHaar/SupportingDocs/TraceContractions.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `traceMulLeft` | Linear functional `X ↦ Tr(A X)`. | **Done:** compose `LinearMap.trace` and `LinearMap.mulLeft`; the implementation is definitionally equal to the original. Shared under `LinearMap`. |
| `partialTraceFirst` | Contracts the first factor against `ρ`. | **Keep with precise naming/documentation.** This acts on a tensor product of endomorphism spaces; the usual partial-trace interpretation needs a bridge. |
| `doubleTraceContract` | Product of two trace pairings extended linearly to tensors. | **Keep in shared support.** The existing tensor-map construction and its evaluation lemma are unchanged. |
| `tripleTraceContract` | Three-factor version. | **Keep in shared support.** Preserve the right-associated tensor and the existing evaluation lemma; no arbitrary-order abstraction is introduced. |

### SupportingDocs/DepolarizingChannel.lean — 3 definitions

Source: [DepolarizingChannel.lean](LeanHaar/SupportingDocs/DepolarizingChannel.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `depolarizingChannel` | Linear map `(Tr(X) I + X)/(δ+1)`. | **Keep the bundled algebraic map in shared support, under `LinearMap`.** It is a particular isotropic formula, not the full parameterized family of physical depolarizing channels. |
| `depolarizingChannelInv` | Candidate inverse `(δ+1)X − Tr(X)I`. | **Keep.** Inverse status appropriately depends on subsequent hypotheses. |
| `depolarizingChannelEquiv` | Linear equivalence under those hypotheses. | **Keep.** Stronger bundled structure earns a separate definition here. |

The pinned Physlib revision `d150395878c339df15a7a8d264ec73f352ec88ae`
([manifest](lake-manifest.json)) has no named depolarizing-channel construction.
It does provide `CPTPMap`, identity and replacement channels, convex mixtures, and
`MState.uniform`. Over `ℂ^d`, for `d > 0`, the formula corresponds to mixing the
identity with replacement by `I/d`, using identity weight `1/(d+1)`. That connection
is not proved here. A future physical-channel layer should reuse those bundles;
our arbitrary-field linear equivalence is not a bundled CPTP map, and its inverse
need not be positive. The definition fixes the noise coefficient via `δ` rather
than exposing an independent noise parameter.

The other five shared modules contain supporting theorems or instances;
they do not introduce more definitions or alternate core constructions.

## Low-order moments and QML

`Moments/k1Moment.lean` and `Moments/k2Moment.lean` now contain no active definitions. They prove
their moment formulas using the shared tensor/swap API. `Moments/k4Moment` retains its
six application-specific coefficient constructions below.

### Moments/k4Moment.lean — 6 definitions

Source: [Moments/k4Moment.lean](LeanHaar/Moments/k4Moment.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `numCyc` | Number of cycles, including fixed points. | **Connect to the existing permutation partition API.** A generic cycle-count bridge is more reusable than an isolated `S₄` counter. |
| `ctIdx` | Natural-number encoding of the five cycle types. | **Private certificate helper, or use a finite type.** Public `Nat` admits meaningless tags. |
| `Pden` | Polynomial denominator factor for the fourth-order formula. | **Private helper.** Use a descriptive lowerCamelCase name if public. |
| `wgNum` | Numerator selected by a cycle-type tag. | **Improve the input type.** Out-of-range tags currently fall into a default case; a finite enumeration expresses the intended domain. |
| `wgVal` | Explicit fourth-order Weingarten rational formula. | **Keep with clear validity conditions.** Lean's division makes it total at denominator zeros, but those values are not the intended Haar formula. Existing `d ≥ 4` hypotheses matter. |
| `coeff` | Weingarten expansion coefficient for an operator. | **Keep with a more descriptive name.** State the dimension range prominently; expose linearity only if useful. |

These are API interpretation issues, not evidence that theorems with appropriate
dimension assumptions are false.

### QML/CostFunction.lean — 2 definitions

Source: [CostFunction.lean](LeanHaar/Applications/QML/CostFunction.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `cost` | Trace expectation after unitary conjugation. | **Keep as an application definition.** Add real-valuedness under appropriate Hermitian/density assumptions. |
| `gradient` | Commutator trace expression intended to represent a derivative. | **Needs a mathematical bridge.** Either name it as a gradient formula/component or prove the derivative theorem for a parameterized circuit. |

`haarExp`, `haarExp₂`, `haarVar`, and `haarVar₂` are removed. The cost moment
theorems and Observations 56/57 use ordinary Haar integrals directly. The variance
statements retain the complex square-moment difference `E[X²] − E[X]²`; identifying
it with Mathlib's real-valued variance still requires real-valuedness and
square-integrability proofs. No replacement expectation or variance API is added.

## Classical shadows

The application has three files. `SnapshotEnsemble` preserves the finite identities
of Observation 58. `UnitarySnapshots` defines the raw projectors, Haar channel, and
named `haarShadow` reconstruction. `Observation59` uses LeanHaar's `k2_moment` to
evaluate the channel, then proves Born-weighted Haar reconstruction unbiasedness.
The separate `HaarShadow` module is merged into these model and result files.
The independent Pauli-shadow application is removed from the current scope and
remains in Git history. No generic reconstruction layer is added.
Generic trace contractions and isotropic-map inversion remain in `SupportingDocs`.

The follow-up adversarial review corrected the initial cleanup, which moved files
without finishing declaration ownership. The pair-index helpers
`toEndMatrix_id_pair` and `toEndMatrix_swap_pair` are deleted: existing matrix and
finite-function lemmas prove the contractions directly. The public
`contract_smul_id_add_smul_swap` in `TensorPower/Trace` contracts
`a I + b 𝔽` with independent coefficients. Observation59 applies it after explicitly
invoking `unitarySnapshotMoment_two`; it has no private contraction wrapper. There is no
`MomentContraction` file. The two trivial dimension aliases use Mathlib directly,
and `SupportingDocs/TraceNotation` is removed. The application and the two extracted
support modules now use `LinearMap.trace` directly, with no replacement local notation.

Three one-use wrappers remain removed: `observableEstimatorVariance`,
`IsTraceSelfAdjoint`, and scalar `thirdMoment`. Their original expressions occur
in the relevant statements. The 2026-11-01 review replaces the private scalar
expansion with public `sum_mul_observableEstimator_sq_eq`; the original Observation 58
subtraction identity is its corollary. `measurementChannel_apply` is restored because
the symmetry, reconstruction, and contraction proofs now share its computation rule.
The original cleanup preserved seven endpoint statements; the subsequent inverse-API
replacement and hypothesis simplifications are recorded below.

The 2026-10-29 follow-up inlines `secondTensorMoment` and `thirdTensorMoment`
in the two Observation 58 identities, preserving their names, hypotheses, and formulas.

### SnapshotEnsemble.lean — 3 definitions

Source: [SnapshotEnsemble.lean](LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `measurementChannel` | Weighted trace-frame map. | **Keep.** `LinearMap` bundling expresses linearity. Physlib's POVM measurement maps require positive complete effects and have different output types or instrument formulas. |
| `invChannel` | Inverse measurement map under bijectivity. | **Keep.** Directly uses `LinearEquiv.ofBijective`; its name supports the estimator API. |
| `observableEstimator` | Trace pairing of an observable with the state estimator. | **Keep.** Expresses the estimated observable. Real-valuedness is separate mathematical work. |

The `SnapshotEnsemble` structure and `outcomeWeight` wrapper are removed. The
one-use `stateEstimator` wrapper is also removed: `observableEstimator` directly
uses `invChannel w S hM (S x)`. The three definitions and the two Observation 58 identities now take explicit `w` and
`S` arguments in namespace `ClassicalShadows`. The identities retain their short
names and formulas; the old nested namespace is removed. The 2026-11-01 follow-up
also removes the derivable `hself` argument from the second identity.

For a physical finite protocol, use Physlib's `P : POVM X n` and a recorded snapshot
family `S`. Its Born probabilities are `P.measure ρ x`; they are derived from the
POVM and the input state, not stored independently. The associated linear map is
`M(A) = ∑ₓ Tr(A Fₓ) Sₓ`, where `Fₓ` are the effects of `P`; invertibility then gives
reconstructed shadows `M⁻¹(Sₓ)`. The present algebraic formulas are the special
case `Fₓ = wₓ Sₓ`. Generalizing them to arbitrary effects would use mixed moments
`∑ₓ Fₓ ⊗ Sₓ` and `∑ₓ Fₓ ⊗ Sₓ ⊗ Sₓ`, and is not part of this removal.

The physical API uses the conditional POVM `POVM.unitaryBasis U` for each basis
setting. Physlib supplies the Born probabilities; `haarProb` supplies the Haar setting
law. There is no new protocol structure, generic inverse estimator, or independent
probability field. The named `haarShadow U b` returns `HermitianMat`, not `MState`:
reconstructed shadows can have negative eigenvalues. A finite POVM at a fixed
unitary does not encode the complete randomized protocol.

Probability normalization here uses completeness such as `∑ₓ wₓ Sₓ = I`, together
with positivity and a density state. Merely requiring `∑ₓ wₓ = 1` is insufficient.
`trace_comp_measurementChannel_comm` proves symmetry for the trace pairing;
`trace_comp_invChannel_comm` transfers it to the inverse. Thus the second Observation 58
identity no longer takes a separate `hself` assumption. `sum_smul_invChannel_eq` and
`sum_mul_observableEstimator_eq` give algebraic reconstruction and observable-mean
identities under bijectivity. These do not assert that arbitrary coefficients are
probabilities, or turn the algebraic square-moment difference into a probabilistic variance.
The two Observation 58 identities remain distinct and retain their formulas.
The finite moments live in tensors of endomorphisms, whereas `momentOp` averages
an endomorphism of a complex tensor state space over Haar measure. `diagAction`
and `tensorPow` form tensor-power operators but do not average them.

### UnitarySnapshots.lean — 4 public definitions

Source: [UnitarySnapshots.lean](LeanHaar/Applications/ClassicalShadows/UnitarySnapshots.lean).

All four definitions appear together before the elementary projector laws, the
Physlib probability bridges, and the tensor-power orbit identity. This module imports no computed moment
formula. The former single-consumer tensor-trace aliases are removed; their
consumer uses the shared tensor-trace theorems directly.

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `basisProjector` | Rank-one projector onto a computational basis vector. | **Keep here.** It anchors the measurement protocol and directly uses `Matrix.single` and `Matrix.toLin'`. Physlib's `MState.pure (Ket.basis b)` represents the same physical object in a different codomain. |
| `unitarySnapshot` | Conjugated computational-basis projector `U† P_b U`. | **Keep here.** Physlib provides unitary conjugation on matrices/states, but using it here requires an explicit matrix-to-endomorphism bridge. Preserve the `star U` orientation. |
| `haarMeasurementChannel` | Actual Born-weighted, entrywise Haar integral. | **Moved from Observation59.** This defines the physical model; Observation59 evaluates it. Bundling its linearity directly remains separate work. |
| `haarShadow` | Reconstructed Hermitian sample `(d + 1) S(U,b) - I`. | **Moved from HaarShadow.** Takes only the recorded unitary and outcome, without a dimension proof or unknown-state argument. Observation59 proves its physical unbiasedness. |

The local contribution candidate [ForPhyslib/POVM.lean](LeanHaar/ForPhyslib/POVM.lean)
depends only on Physlib and extends its existing `POVM` with
`POVM.unitaryBasis` and `POVM.measure_eq_trace`; these extensions are not yet upstream.
The application-specific `measure_unitaryBasis` identifies
its Born probabilities with the snapshot trace coefficients, and
`haarMeasurementChannel_eq_integral_measure` connects these probabilities to the
Haar average on physical `MState` inputs. The channel retains its linear extension
to arbitrary operators; there is no new local probability or weight definition.
`POVM.unitaryBasis_mats_mat` exposes the effect matrix; `toMatrix'_unitarySnapshot`
connects the raw snapshot to it. `LinearMap.toMatrix'_toLin'` cancels the
matrix–endomorphism–matrix round trip. These replace duplicate unfolding in the
Born-rule and Haar proofs. The Pauli-only `POVM.unitaryBasis_mats_apply` is removed.
`POVM.continuous_unitaryBasis_mats`, formerly a private lemma of Observation59, now sits
beside the definition and holds for any finite index type.

The optional channel-mixture and depolarizing-channel contribution is deferred in a
local Git stash; see [ModuleMap](docs/ModuleMap.md#physlib-extensions-examples-and-checks).
It is outside the active library. The algebraic `LinearMap.depolarizingChannel`
and its inverse remain in use by Observation59.

### Observation59.lean — no public definitions

[Observation59](LeanHaar/Applications/ClassicalShadows/Observation59.lean)
now owns `unitarySnapshotMoment_two`: it applies the existing `k2_moment` to each
projector tensor square, then sums the `d` equal contributions. The sum is written
directly in the statements; the `unitarySnapshotMoment` wrapper is removed. The
second-moment and channel-formula names and formulas are retained. The four public
moment/channel/inverse results now require only `[Fact (2 ≤ d)]`; the redundant
`[NeZero d]` is derived locally where the existing core moment theorem needs it.
The one-consumer entrywise contraction is private, with inversion invariance made explicit.
This file does not reprove the general second-moment result. Consumers of this corollary import Observation59 rather than
the model module. The entrywise contraction, evaluation
of the integral channel for `d ≥ 2`, and its two inverse identities follow there.
`haarMeasurementChannel_leftInverse` and `haarMeasurementChannel_rightInverse` state
that `(d + 1) A - Tr(A) I` inverts the actual Haar channel in both orders, reusing
the shared depolarizing-map algebra. The old `haarMeasurementChannelEquiv` wrapper,
its packaging lemmas, and the unused `endOf_haarShadow` compatibility theorem are removed.
`haarShadow_unbiased` now follows in the same file: the existing channel formula
and Physlib's normalized Born distribution imply that the reconstructed shadow's
Haar expectation is the input state, for `d ≥ 2`. Its statement is unchanged.
Only the continuity and entry-integral conversion helpers needed by this proof are
private, including the private definition `entryCLM`. They avoid a local
`ContinuousENorm` workaround without changing Physlib's general instance inference.
No second measurement channel or abstract inverse API is introduced.

The finite model uses tensors of endomorphisms; the Haar model uses endomorphisms
of `TensV`. No identification between these spaces or formal instantiation of
the finite-ensemble theorems by the continuous Haar model is proved. Such bridges,
positivity, normalization, and statistical variance interpretation are additional mathematics,
not consequences of reorganizing files.


### Retired infrastructure

The separate `HaarShadow.lean` module is removed after moving its definition to
`UnitarySnapshots` and its correctness proof to `Observation59`; their public names
and formulas remain available. The provisional `Reconstruction.lean` module and its
generic channel/inverse API remain removed, together with duplicate Haar inverse proofs.

`PauliShadow.lean` and its `PauliAxis`, `pauliBasisRotation`, `pauliShadow`, and
`localPauliShadow` APIs are removed from the current scope (2026-11-02). They were
independent of Observations 58/59 and remain available in Git history. Their
single-qubit unbiasedness proof was complete; multi-qubit unbiasedness was not
proved. Restoring them should serve a concrete Pauli application, rather than add
infrastructure to the Haar calculation.

## Magic monotone and brickwork applications

Fixed four-copy/four-qubit choices are acceptable application vocabulary; they
need not all become generic Mathlib definitions.

### SingleGateMoment.lean — 1 definition

Source: [SingleGateMoment.lean](LeanHaar/Applications/MagicMonotone/SingleGateMoment.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `vecMomentOp` | Fourth-moment formula as a sum of continuous rank-one operators. | **Keep the bundling.** Its genuine Haar-moment interpretation relies on `d ≥ 4`; the totalized rational formula does not supply the desired moment in smaller dimensions. |

### BrickworkLayers.lean — 16 definitions/abbreviations

Source: [BrickworkLayers.lean](LeanHaar/Applications/MagicMonotone/BrickworkLayers.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `Copies` | Four replica labels. | **Keep application shorthand.** |
| `Qubits` | Four qubit labels. | **Keep**, but it is definitionally the same type as `Copies`; the names do not prevent mixing them. |
| `RegOp` | Endomorphisms of the replicated register. | **Keep.** Direct use of the standard endomorphism type. |
| `Vecs` | Euclidean space of vectorized operator entries. | **Keep**, though a more descriptive public name would help. |
| `PermPair` | Pair of copy permutations. | **Keep.** Useful canonical index type. |
| `gateOn` | Copy permutation supported on chosen qubits. | **Keep**, clarifying that it is a replica permutation operator, not a physical unitary gate parameter. |
| `V12` | Specialization to qubits 1–2. | **Keep as application vocabulary.** Paper notation can be scoped over a descriptive name. |
| `V34` | Specialization to qubits 3–4. | **Same assessment.** |
| `V23` | Specialization to qubits 2–3. | **Same assessment.** |
| `V41` | Specialization across the periodic boundary. | **Same assessment**, documenting the boundary convention. |
| `hsOverlap` | Inner product of vectorized endomorphisms. | **Keep as application vocabulary.** Its general trace identity now comes from `TensorPower/Vectorization`; the wrapper itself need not move into the core. |
| `layerAKet` | Vectorized permutation operator for layer A. | **Keep the curried family.** It appears directly in the paper-facing statements; typed lambdas adapt it to pair-indexed calculus. |
| `layerBKet` | Corresponding family for layer B. | **Same assessment.** |
| `layerA` | Explicit rank-one sum for layer A. | **Keep.** A continuous linear map on the vectorized operator space. `MagicMonotone.integral_vecActOn_layerA` proves its independent-gate Haar interpretation. |
| `layerB` | Corresponding layer B operator. | **Same assessment.** |
| `wgPair` | Product of two gate weights. | **Keep.** An explicit matrix on `PermPair` may simplify contractions. |

The aliases `regPerm` and `wg` and their forwarding lemmas are removed. Use
`sitePerm 2` and `K4.wgVal 4` directly; the named gate positions and layer formulas remain.

The redundant public adapters `ketA` and `ketB` were removed on 2026-11-03.
Use `(fun s : PermPair => layerAKet s.1 s.2)` and similarly for layer B.
The pair-sum lemmas remain, with definitionally equal statements; the paper-facing
Equations 22–25 retain their existing statements.

### Equation24.lean — 2 definitions

Source: [Equation24.lean](LeanHaar/Applications/MagicMonotone/Equation24.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `twoLayerMoment` | Composition of the two algebraic layer sums. | **Keep `layerA ∘L layerB`.** It acts B then A on observables, following the source's Heisenberg convention. `MagicMonotone.integral_twoLayer_endVec` proves its independent-gate Haar interpretation. |
| `twoLayerKernel` | Weighted contraction of interlayer overlaps. | **Keep.** A matrix-product formulation may simplify it. The ket families are not established as orthonormal bases, so avoid that interpretation. |

### Shared circuit and four-qubit interface — 2026-11-12

| Module / public definitions | Purpose and scope |
| --- | --- |
| `Circuits/Register`: `registerEquiv`, `copySiteEquiv` | Shared site and copy coordinates; site zero remains the least significant digit. |
| `Circuits/HaarMoment`: `MomentSpace`, `MomentOperator`, `vecActOn`, `vecActOnHom`, `haarMoment`, `gateMoment`, `operatorMap` | One vectorized action and its Haar moments, with ordinary-operator conversion. Existing names and meanings are preserved; the explicit inverse-Gram formula requires `k ≤ d`. |
| `Circuits/SitePermutation`: `sitePerm` | Site-wise copy permutations for any register and copy count; multiplication and Gram factorization are shared. `sitePerm_const` identifies uniform site permutations with core `permOp`. Matrix construction, `shift` and `relabel` remain private. |
| `Circuits/Layer` | Disjoint-gate entries, commutation, order independence and moment self-adjointness; the covering-layer Weingarten formula requires a partition and `k ≤ q ^ s`. Index and entry-proof helpers are private. |
| `Circuits/Schedule`: `scheduleProduct` | Chronological composition: the first listed gate acts first. |
| `Circuits/LocalGate`: `tensorUnitary`, `localRead`, `placeUnitary` | Tensor-product construction, reading an ordered block and placing its gate with identity on the complement. The former `UnitaryTensor` declarations are kept together with their placement consumer. |
| `Circuits/Circuit`: `circuitUnitary`, `circuitMoment` | Sampled circuits and their independent-gate Haar moments for any copy count. Includes `integral_scheduleProduct`, formerly in `IndependentMoments`, proving noncommutative independence factorization. |
| `Circuits/Brickwork`: `oddEdge`, `evenEdge`, `brickworkLayer`, `oddGate`, `evenGate`, `brickworkSchedule`, `brickworkUnitary`, `brickworkMoment` | Matching geometry, site-to-gate assignments and evaluated moments; schedules use literal matching-layer depth. |
| `MagicMonotone/HaarLayers`: `layerUnitaryA`, `layerUnitaryB` | The paper's two sampled layers, defined through the shared `circuitUnitary`. Their existing Haar identities follow from the general layer formula. The hand-written `LayerGates` module and compatibility glue are removed. |

The unused alternate tensor-averaging route, including `EuclideanTensor`, is removed
under the minimum-infrastructure decision. Physical `tensorUnitary` still supports
unequal factors for placement; no unequal-factor *moment factorization* API is retained.

Sampling still uses products of `haarProb 4`, never global `haarProb 16`. Physical A
then B is `B * A`; its Heisenberg average is `layerA ∘L layerB`, the adjoint of
`brickworkMoment 2 4 2 2`. The equation statements and product-Haar sampling interface
are preserved. `MagicMonotone.vecMomentOp` remains the explicit fourth-moment sum,
identified with `haarMoment d 4` only under `4 ≤ d`.

## Retained standalone examples

The user chose to preserve these three independent examples under descriptive
module names. The unused `HilbertSpace` wrapper and its original Schur example,
the `Example` smoke test, and the two duplicate root-namespace Pauli implementations
are removed. The older proofs remain available in Git history.

### Examples/UnitaryCommutant.lean — 1 definition

Source: [UnitaryCommutant.lean](LeanHaar/Examples/UnitaryCommutant.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `stdRep` | Standard two-dimensional unitary representation. | **Retained.** This is the representation used by the standalone irreducibility/Schur-lemma proof, independent of the tensor-power library. |

### Examples/EulerAngleIntegral.lean — 4 definitions

Source: [EulerAngleIntegral.lean](LeanHaar/Examples/EulerAngleIntegral.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `sigmaZ` | Explicit Pauli Z matrix. | **Retained unchanged in this coordinate example.** Reusing Physlib's matrix would be a separate proof cleanup. |
| `U` | Euler-angle matrix formula. | **Retained.** A descriptive namespace and unitarity theorem remain possible improvements. |
| `U_dagger` | Expanded conjugate-transpose formula. | **Retained.** Deriving this through conjugate transpose would avoid maintaining two coordinate formulas. |
| `haarIntegral` | Unnormalized angular integral with sine weight. | **Retained with explicit documentation.** Its constant mass is `8π²`; no identification with normalized Haar measure is proved. |

### Examples/PauliTwirling.lean — 2 definitions

Source: [PauliTwirling.lean](LeanHaar/Examples/PauliTwirling.lean).

| Definition | Meaning | Assessment |
| --- | --- | --- |
| `pauliTwirl` | Namespaced four-Pauli conjugation average. | **Retained as the single implementation.** It reuses Physlib's Pauli matrices. |
| `blochState` | Bloch-form matrix with real coefficients. | **Retained with clarified documentation.** Positivity needs the unit-ball condition, which the algebraic twirl identity does not require. |

## Instance audit — 14 instances

Instances determine whether the definitions compose cleanly and are included
separately from the 103-definition count. This count includes the two local DCT
instances; shared application support retains each instance once.

| Location / instances | Assessment |
| --- | --- |
| TensorPower/Matrix: `tensV_module_finite` | **Done: keep beside the tensor basis.** Globally available without importing DCT. |
| DCT: `neZero_card_perm` | **Done: local instance.** Characteristic-zero/Maschke support. |
| DCT: `permModule_finite_over_endRing` | **Done: local instance.** Technical density-theorem support. |
| Haar: `instCompactSpaceUnitaryGroup` | **Keep.** Genuine structural fact; generalization to other finite index types is deferred. |
| Haar: `instSecondCountableMatrix` | **Keep the current bridge.** Direct inference with existing Haar imports failed without it. |
| Haar: `instMeasurableSpaceUnitaryGroup`, `instBorelSpaceUnitaryGroup` | **Keep until a tested canonical replacement exists.** Inference failed without these. General subtype APIs alone do not justify deleting them. |
| Haar: `instIsProbabilityMeasureHaarProb`, `instIsMulLeftInvariantHaarProb` | **Keep.** Appropriate properties of the named measure. |
| SupportingDocs/HaarInvariance: `instIsHaarMeasureHaarProb` | **Done: keep in shared application support.** The core Haar file is unchanged. |
| SupportingDocs/HaarInvariance: `instInnerRegularHaarProb` | **Retained unchanged.** A later redundancy check may use Mathlib inference; no instance was removed during extraction. |
| SupportingDocs/HaarInvariance: `instIsMulRightInvariantHaarProb`, `instIsInvInvariantHaarProb` | **Done: keep in shared application support**, each declared once. |
| Examples/UnitaryCommutant: `IsIrreducible stdRep` | **Retained.** Supports the preserved standalone Schur-lemma example. |

Sources for supporting instances: [HaarInvariance.lean](LeanHaar/SupportingDocs/HaarInvariance.lean)
and the corresponding modules linked above.

## Remaining work within the application scope

These are review candidates, not changes already implemented:

1. **Shared conveniences:** assess whether `conjBy` or `tensorPow`
   would become clearer by using existing constructions more directly. Preserve
   useful application names and conversion equations; do not change core `endOf`,
   `diagAction`, or the vectorization implementation for this work.
2. **Fourth-moment API:** review the cycle-type tags and private certificate
   helpers, retain explicit `wgVal` formulas and dimension assumptions, and connect
   `coeff` to `weingarten_solution_eq_inv` with an application theorem if useful.
3. **Circuit interpretation:** the independent-gate Haar identification is proved
   in `HaarLayers`; the §9 cleanup shares its dimension- and copy-generic tensor
   factorization (2026-11-11). The four-qubit endpoint remains the circuit moment
   and its kernel. A scalar stabilizer-purity evaluation is a separate application.
4. **Mathematical interpretation:** clarify QML `gradient` and the square-moment
   variance formulas, and preserve the algebraic ensemble layer. Actual derivative
   and probabilistic variance theorems are additional mathematical work; moving
   definitions alone does not establish them.
5. **Classical-shadow interpretation bridges:** relate the formal tensor
   contractions to endomorphisms of the tensor-product state space, and connect
   the Haar model to Physlib's existing physical-state, POVM, and CPTP interfaces.
   Preserve the algebraic inverse, which need not be positive. The named
   trace-symmetry wrapper was removed; do not recreate it without another consumer.

## Deferred core and prototype work

The earlier suggestions to replace `endOf`,
rebundle `toEndMatrix`/`momentOp`, hide `momentMatrix`, generalize the base
field/module, or restore GL/unitary representation wrappers are deferred under
the current scope of further core work. There is no pending task to
restore the stashed public permutation representation module.

The obsolete wrappers and duplicate prototypes are now removed. Further changes
to the three retained examples' definitions remain separate mathematical/API work;
their file moves did not alter their proofs.
