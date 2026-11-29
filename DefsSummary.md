# Definition summary

Verified against the working tree on 2026-11-29: **40 library modules,
81 explicit definitions/abbreviations (75 public, 6 private), and
15 explicit instances**. Counts exclude the umbrella, standalone brickwork package,
tests, dependencies, commented code, local notation, local `let` bindings and generated declarations.

This is an inventory of the current interfaces and their mathematical roles.
See [ModuleMap](docs/ModuleMap.md) for dependencies and
[ApplicationCleanupGuide](ApplicationCleanupGuide.md) for review criteria.
Implementation history and proposed work belong in review records.

## Core algebra and Haar integration

### TensorPower — 6 definitions/abbreviations

Source: [TensorPower.lean](LeanHaar/TensorPower.lean). Names are under `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `TensV` | Abbreviation for the `k`-fold tensor power of `Fin d → ℂ`. | Common state space for the core library. |
| `permAction` | Monoid homomorphism from copy permutations to linear equivalences. | Bundles the permutation action and its laws. |
| `permOp` | Underlying linear endomorphism of `permAction`. | Operator interface for spans, traces and moment formulas. |
| `permImage` | Set of permutation operators. | Appears in the centralizer and spanning statements. |
| `diagAction` | Monoid homomorphism sending an endomorphism to its tensor power. | Applies the same map to all copies; generally not additive in that map. |
| `diagImage` | Set of tensor powers of arbitrary endomorphisms. | The diagonal side of Schur–Weyl duality. |

### TensorPower/Matrix — 4 definitions

Source: [Matrix.lean](LeanHaar/TensorPower/Matrix.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `tensorBasis` | Standard tensor-product basis. | Fixes coordinates for the core tensor space. |
| `toEndMatrix` | Linear equivalence from endomorphisms to matrices in that basis. | Shared coordinate conversion for centralizer proofs, integration and vectorization. |
| `tensorOp` | Tensor product of a family of matrix operators. | Handles different operators on different copies. |
| `tensorPow` | Constant-family specialization of `tensorOp`. | Matrix-facing tensor power, related to `diagAction` by `diagAction_eq_tensorPow`. |

### TensorPower/Vectorization — 1 definition

Source: [Vectorization.lean](LeanHaar/TensorPower/Vectorization.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `endVec` | Linear equivalence from tensor-power endomorphisms to their matrix entries in Euclidean space. | Supplies vectorization, its inverse, and the trace/inner-product bridge. |

The coordinates are indexed by row–column pairs. Mathlib's `Matrix.vec` uses a
different ordering, so substitution requires the appropriate reindexing.
`endVec.symm`, `map_sum` and `map_smul` provide the inverse and linearity interface.

### TensorPower/Swap — 1 definition

Source: [Swap.lean](LeanHaar/TensorPower/Swap.lean). `𝔽` and its two-factor laws are in the
root namespace; `toEndMatrix_swap` is under `SchurWeyl`.

| Name | Role |
| --- | --- |
| `𝔽` | Swap endomorphism of the two-factor tensor power, defined through `permOp`. Its laws support second moments and contractions. |

### TensorPower/Trace — 1 definition

Source: [Trace.lean](LeanHaar/TensorPower/Trace.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `conjBy` | Matrix conjugation `U M U†`. | Shared matrix-facing conjugation notation. |

The module proves the traces of tensor products and tensor powers, the swap contraction
`Tr(𝔽 (A ⊗ B)) = Tr(A B)`, and their coordinate forms. It uses no Haar integral.

### DCT — 3 private definitions/abbreviations

Source: [DCT.lean](LeanHaar/DCT.lean).

| Name | Role |
| --- | --- |
| `permRep` | Converts `permAction` to Mathlib's representation interface for Maschke and density. |
| `PermModule` | Abbreviation for the group-algebra module supplied by `permRep.asModule`. |
| `doubleCentralizerToEndEndModule` | Turns a double-centralizer element into an endomorphism over the commutant. |

The proof uses `Representation.asAlgebraHom` for the group-algebra action.
Its semisimplicity and density helpers are private theorems.

### PermutationCentralizer — 1 private definition

Source: [PermutationCentralizer.lean](LeanHaar/PermutationCentralizer.lean).

| Name | Role |
| --- | --- |
| `pairCount` | Joint multiplicities of index pairs, as finitely supported polynomial exponents. Classifies the permutation orbits used by the polynomial proof. |

### WeingartenInverse — 1 definition

Source: [WeingartenInverse.lean](LeanHaar/WeingartenInverse.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `weingartenGram` | Matrix of trace pairings between permutation operators. | Its inverse gives the unique coefficient vector when `k ≤ d`. |

The right-hand side of the coefficient system is the trace pairing
`LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ O)`. Vectorized formulas express
the same pairing through `inner` and `endVec`.

### Haar — 4 definitions

Source: [Haar.lean](LeanHaar/Haar.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `haarProb` | `Measure` on the unitary group, normalized to total mass one. | The sampling law for Haar integrals. |
| `actOn` | Conjugation of an operator by the tensor power of a unitary. | The integrand's operator action. |
| `momentMatrix` | Entrywise integral of the conjugated operator's matrix. | Implements integration in finite-dimensional coordinates. |
| `momentOp` | Ordinary function from operators to their Haar averages. | Principal public moment operation, obtained from `momentMatrix` by the inverse coordinate equivalence. |

### Core modules with no definitions

| Module | Main role |
| --- | --- |
| [Commutation](LeanHaar/Commutation.lean) | Permutation operators commute with diagonal tensor actions. |
| [SchurWeyl](LeanHaar/SchurWeyl.lean) | Centralizer equality between diagonal actions and the span of permutations. |
| [Weingarten](LeanHaar/Weingarten.lean) | Gram-system solvability and the permutation trace/inner-product bridge. |

## Shared tensor, trace and channel support

The three `SupportingDocs` modules contain **7 definitions** and four Haar instances.
They supply shared mathematics without importing application modules or evaluated moments.

### TraceContractions — 4 definitions

Source: [TraceContractions.lean](LeanHaar/SupportingDocs/TraceContractions.lean).
Names are under `LinearMap`.

| Name | Type or operation |
| --- | --- |
| `traceMulLeft` | Linear functional `X ↦ Tr(A X)`, using the existing trace and multiplication maps. |
| `partialTraceFirst` | Linear contraction `X ⊗ Y ↦ Tr(ρ X) • Y`. |
| `doubleTraceContract` | Linear contraction `X ⊗ Y ↦ Tr(A X) Tr(B Y)`. |
| `tripleTraceContract` | Three-factor version on the right-associated tensor product. |

These maps act on formal tensors of endomorphism spaces. A partial-trace
interpretation on endomorphisms of a tensor-product state space needs an identification
between those spaces.

### DepolarizingChannel — 3 definitions

Source: [DepolarizingChannel.lean](LeanHaar/SupportingDocs/DepolarizingChannel.lean).
Names are under `LinearMap`, over an arbitrary field and module.

| Name | Type or operation |
| --- | --- |
| `depolarizingChannel` | Linear map `X ↦ (δ + 1)⁻¹ • (Tr(X) I + X)`. |
| `depolarizingChannelInv` | Candidate inverse `X ↦ (δ + 1) X − Tr(X) I`. |
| `depolarizingChannelEquiv` | Linear equivalence assuming `Tr(I) = δ` and `δ + 1 ≠ 0`. |

This is the isotropic formula used by the shadow measurement channel. The interface
is algebraic, not a bundled physical channel; its inverse need not preserve positivity.

### Support modules with no definitions

| Module | Main role |
| --- | --- |
| [HaarInvariance](LeanHaar/SupportingDocs/HaarInvariance.lean) | Compact-group invariance, integration facts and four measure instances. |

## Evaluated moments

### Moments/TraceMoments — 2 definitions

Source: [TraceMoments.lean](LeanHaar/Moments/TraceMoments.lean).

| Name | Role |
| --- | --- |
| `cId` | Identity coefficient in the second moment of `M ⊗ M`. |
| `cSwap` | Swap coefficient in the same formula. |

Both depend on the input matrix. The module derives matrix and trace corollaries
from the first- and second-moment theorems. The first moment requires `[NeZero d]`;
the second-moment corollaries require only `[Fact (2 ≤ d)]`.

### Moments/k4Moment — 6 public definitions

Source: [k4Moment.lean](LeanHaar/Moments/k4Moment.lean), namespace `SchurWeyl.K4`.

| Name | Role and scope |
| --- | --- |
| `numCyc` | Number of cycles of a permutation of four elements, including fixed points; uses its cycle type. |
| `ctIdx` | Natural-number encoding of the five cycle types. |
| `Pden` | Polynomial denominator factor in the fourth-order rational formula. |
| `wgNum` | Numerator selected by a natural-number cycle tag; other tags use its default branch. |
| `wgVal` | Explicit fourth-order Weingarten rational formula. |
| `coeff` | Expansion coefficient obtained by summing `wgVal` times permutation trace pairings. |

All six are public, including the arithmetic helpers. Lean division is total,
but the Haar fourth-moment identity is proved under `4 ≤ d`.

| Module with no definitions | Main role |
| --- | --- |
| [Moments/k1Moment](LeanHaar/Moments/k1Moment.lean) | First-moment trace-over-dimension formula, with `[NeZero d]`. |
| [Moments/k2Moment](LeanHaar/Moments/k2Moment.lean) | Second-moment identity/swap formula, with `[Fact (2 ≤ d)]`. |

## QML

### CostFunction — 2 definitions

Source: [CostFunction.lean](LeanHaar/Applications/QML/CostFunction.lean), namespace `QML`.

| Name | Type or operation | Interpretation |
| --- | --- | --- |
| `cost` | Complex trace `Tr(U ρ U† O)`. | Cost expression for the unitary circuit. |
| `gradient` | Complex commutator trace for a circuit split into `UA`, `UB`. | A gradient expression; identification with a parameterized-circuit derivative requires a separate theorem. |

Haar expectations use `haarProb` directly. The variance-labelled results are
complex square-moment differences; a probabilistic variance interpretation needs
real-valuedness and the corresponding integrability facts.

| Module with no definitions | Main role |
| --- | --- |
| [CommutatorMoments](LeanHaar/Applications/QML/CommutatorMoments.lean) | Inverse-conjugation and squared-commutator integrals for Observation57. |
| [Observation56](LeanHaar/Applications/QML/Observation56.lean) | Cost mean and square-moment-difference identities. |
| [Observation57](LeanHaar/Applications/QML/Observation57.lean) | Gradient mean and square-moment-difference identities. |

## Classical shadows and Physlib support

### SnapshotEnsemble — 3 definitions

Source: [SnapshotEnsemble.lean](LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean),
namespace `ClassicalShadows`. Inputs are explicit weights `w`, snapshots `S`, and,
where needed, bijectivity of the measurement map.

| Name | Type or operation |
| --- | --- |
| `measurementChannel` | Linear map `A ↦ ∑ x, w x • (Tr(A ∘ S x) • S x)`. |
| `invChannel` | Inverse measurement map, bundled as a linear equivalence under bijectivity. |
| `observableEstimator` | Trace pairing of an observable with `invChannel w S hM (S x)`. |

Observation 58's identities are finite algebraic tensor-contraction formulas. The
inputs need not be probabilities or positive operators. For a physical interpretation
with effects `Fₓ = wₓ Sₓ`, positivity and completeness `∑ₓ Fₓ = I` matter;
`∑ₓ wₓ = 1` alone is insufficient. Trace-pairing symmetry of the channel and its
inverse is proved in this module. Its square-moment identities do not by themselves
assert a probabilistic variance theorem.
`sum_smul_invChannel_eq` and `sum_mul_observableEstimator_eq` provide algebraic
reconstruction and observable-mean identities under bijectivity.

### UnitarySnapshots — 4 definitions

Source: [UnitarySnapshots.lean](LeanHaar/Applications/ClassicalShadows/UnitarySnapshots.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `basisProjector` | Endomorphism projecting onto a computational-basis vector. | Recorded outcome before basis rotation. |
| `unitarySnapshot` | Conjugated projector `U† P_b U`, as an endomorphism. | Raw recorded snapshot. |
| `haarMeasurementChannel` | Born-weighted, entrywise Haar integral, extended linearly to arbitrary operators. | Defines the model evaluated by Observation59. |
| `haarShadow` | Hermitian matrix `(d + 1) S(U,b) − I`. | Reconstructed sample; need not be positive and is not an `MState`. |

`POVM.unitaryBasis U` supplies the conditional measurement for each setting.
Physlib's `POVM.measure` supplies Born probabilities and `haarProb` supplies the
setting distribution. `measure_unitaryBasis` and
`haarMeasurementChannel_eq_integral_measure` connect the trace coefficients to
those probabilities on physical states. This module imports no computed moment formula.

### ForPhyslib/POVM — 1 definition

Source: [POVM.lean](LeanHaar/ForPhyslib/POVM.lean), namespace `POVM`.

| Name | Role |
| --- | --- |
| `unitaryBasis` | POVM of a unitarily rotated orthonormal basis, for any finite index type. |

The module extends Physlib using only its APIs. Effect-matrix, continuity and
Born trace lemmas support the shadow application. These are local contribution
candidates, not upstream Physlib declarations.

### Observation59 — 1 private definition

Source: [Observation59.lean](LeanHaar/Applications/ClassicalShadows/Observation59.lean).

| Name | Role |
| --- | --- |
| `entryCLM` | Real continuous linear map evaluating an entry of a complex Hermitian matrix. Used for entrywise integration. |

`unitarySnapshotMoment_two` applies `k2_moment` to projector tensor squares and sums
over outcomes. The channel formula, both inverse identities and Born-weighted
unbiasedness follow under `[Fact (2 ≤ d)]`. The inverse uses the shared algebraic
depolarizing map. The finite tensor-of-endomorphisms model in SnapshotEnsemble is
not formally instantiated by this continuous Haar model.

## Magic monotone application

### SingleGateMoment — 1 definition

Source: [SingleGateMoment.lean](LeanHaar/Applications/MagicMonotone/SingleGateMoment.lean).

| Name | Role |
| --- | --- |
| `vecMomentOp` | Continuous linear map given by the fourth-order rank-one Weingarten sum. Identified with the Haar fourth moment under `4 ≤ d`. |

### BrickworkLayers — 16 definitions/abbreviations

Source: [BrickworkLayers.lean](LeanHaar/Applications/MagicMonotone/BrickworkLayers.lean).

| Names | Role |
| --- | --- |
| `Copies`, `Qubits` | Abbreviations for `Fin 4`. They name replicas and sites but are not distinct types. |
| `RegOp`, `Vecs` | Abbreviations for replicated-register endomorphisms and their vectorized Euclidean space. |
| `PermPair` | Abbreviation for a pair of copy permutations. |
| `gateOn` | Copy permutation supported on chosen qubits; not a sampled physical gate. |
| `V12`, `V34`, `V23`, `V41` | Copy permutations on the four named edges, including the periodic edge. |
| `hsOverlap` | Inner product of vectorized operators. General trace laws come from `TensorPower/Vectorization`; site factorization comes from `Circuits/SitePermutation`. |
| `layerAKet`, `layerBKet` | Vectorized permutation families for the two matchings. |
| `layerA`, `layerB` | Explicit continuous rank-one sums for the two layers. Their independent-gate Haar interpretation is proved in HaarLayers. |
| `wgPair` | Product of the two gate weights, indexed by pairs of permutations. |

### Equation24 — 2 definitions

Source: [Equation24.lean](LeanHaar/Applications/MagicMonotone/Equation24.lean).

| Name | Role |
| --- | --- |
| `twoLayerMoment` | Composition `layerA ∘L layerB`: B acts first on observables, matching physical A-then-B evolution in the Heisenberg picture. |
| `twoLayerKernel` | Weighted contraction of interlayer overlaps. The ket families are not asserted to be orthonormal bases. |

### HaarLayers — 2 definitions

Source: [HaarLayers.lean](LeanHaar/Applications/MagicMonotone/HaarLayers.lean).

| Names | Role |
| --- | --- |
| `layerUnitaryA`, `layerUnitaryB` | Sampled physical four-qubit layers, each an explicit product of two `placeUnitary` gates on its ordered matching. |

Sampling uses independent Haar two-qubit gates (`haarProb 4`), not a global
four-qubit Haar gate (`haarProb 16`). The physical A-then-B product is `B * A`;
its Heisenberg average is `layerA ∘L layerB`.

[RankOneCalculus](LeanHaar/Applications/MagicMonotone/RankOneCalculus.lean) has no
definitions. Its finite rank-one composition and kernel identities, under
`InnerProductSpace`, support Equation24.

## Reusable circuits

The five modules expose four constructions. All are on arbitrary register sizes,
local dimensions and copy counts; circuit schedules have uniform gate arity.

| Module | Public definition | Mathematical role |
| --- | --- | --- |
| [LocalGate](LeanHaar/Circuits/LocalGate.lean) | `placeUnitary` | Continuous homomorphism extending a local unitary by identity on the complementary configurations. |
| [HaarMoment](LeanHaar/Circuits/HaarMoment.lean) | `vecActOn` | Continuous monoid homomorphism representing tensor-power conjugation on vectorized operators; `vecActOn_endVec` connects it to core `actOn`. |
| [Circuit](LeanHaar/Circuits/Circuit.lean) | `circuitMoment` | Chronological product of local Haar averages, proved equal to the independent-sample integral. |
| [SitePermutation](LeanHaar/Circuits/SitePermutation.lean) | `sitePerm` | Site-wise copy permutations used in the layer formula and overlap factorization. |
| [Layer](LeanHaar/Circuits/Layer.lean) | — | Disjoint-gate laws and the covering-layer Weingarten formula. |

`SitePermutation` has one private `copySiteEquiv` for coordinate regrouping.
The remaining constructor intermediates are local terms. Coordinates use Mathlib's
`finFunctionFinEquiv`; site zero is the least significant digit. Local/global Haar
averages are ordinary integrals. `endVec.symm.conj` transports a continuous
superoperator, coerced to a linear map, back to ordinary operators.

A covering layer is specified by `Fin m × Fin s ≃ Fin n`. Its Weingarten expansion
requires `k ≤ q ^ s`. General circuits need no covering or stable-range assumption:
partial, overlapping, repeated-support and empty schedules are allowed.

## Local brickwork application

The local `applications/brickwork` package owns periodic geometry, its protocol
and two-copy sector calculations. `/applications/` is ignored and is not included
in repository commits. The following inventory describes that local work; it is
outside the library counts above and is not imported by LeanHaar.

| Module | Definitions / purpose |
| --- | --- |
| Brickwork | `ringPairs`, `brickworkSchedule`, `brickworkMoment`: periodic matchings and a protocol whose depth counts matching layers. |
| TwoCopySectors | `twoCopySector`: orthogonal sector projectors. Private character/index helpers support its proofs. |
| SectorReduction | `twoCopySectorKernel`: coefficients with output rows and input-normalized columns. Private `sectorProjection` supports reduction. |
| SectorKernel | Weighted orthogonal-family compression, composition and adjoint identities. |
| CircuitStochastic | Physical sector coefficients are real, nonnegative and column-stochastic under the stated dimension assumptions. |
| HaarSectors | Global-Haar parity weights and the local four-state kernel, using `k2_moment`. |
| MatchingSectors | Full-matching factorization into local two-site coefficients. |
| SectorDynamics | Circuit parity, stationary weights and Haar equilibrium. |

Arbitrary superoperators can have complex sector coefficients. Stochasticity and
kernel composition require the hypotheses of their theorems. Product local Haar
sampling and global Haar averaging are distinct ensembles. See the application's
module map for the probability and CP results.

## Standalone examples

| Module | Definitions | Role and limits |
| --- | --- | --- |
| [UnitaryCommutant](LeanHaar/Examples/UnitaryCommutant.lean) | `stdRep` — 1 | Standard two-dimensional unitary representation for the standalone irreducibility/Schur-lemma proof. |
| [EulerAngleIntegral](LeanHaar/Examples/EulerAngleIntegral.lean) | `sigmaZ`, `U`, `U_dagger`, `haarIntegral` — 4 | Coordinate Pauli matrix, Euler-angle matrix formula, expanded adjoint and angular integral. The integral has mass `8π²`; identification with normalized Haar measure is not proved. |
| [PauliTwirling](LeanHaar/Examples/PauliTwirling.lean) | `pauliTwirl`, `blochState` — 2 | Four-Pauli conjugation average and a real-parameter Bloch matrix, using Physlib's Pauli matrices. The algebraic twirl theorem does not require the positivity condition for physical Bloch states. |

## Explicit instances — 15

This counts source-level `instance` declarations, including the two local DCT
instances. It does not count inferred instances or proof-local `letI` bindings.

| Module | Instances | Role |
| --- | --- | --- |
| TensorPower/Matrix | `tensV_module_finite` — 1 | Finite-dimensionality of the tensor space. |
| DCT | `neZero_card_perm`, `permModule_finite_over_endRing` — 2, local | Maschke characteristic condition and finiteness for density. |
| Haar | `instCompactSpaceUnitaryGroup`, `instSecondCountableMatrix`, `instSecondCountableUnitaryGroup`, `instMeasurableSpaceUnitaryGroup`, `instBorelSpaceUnitaryGroup` — 5 | Topological and measurable structure for integration on the unitary group. |
| Haar | `instIsProbabilityMeasureHaarProb`, `instIsMulLeftInvariantHaarProb` — 2 | Normalization and left invariance of `haarProb`. |
| SupportingDocs/HaarInvariance | `instIsHaarMeasureHaarProb`, `instInnerRegularHaarProb`, `instIsMulRightInvariantHaarProb`, `instIsInvInvariantHaarProb` — 4 | Haar regularity, right invariance and inversion invariance. |
| Examples/UnitaryCommutant | Unnamed `Representation.IsIrreducible stdRep` instance — 1 | Supports the example's Schur-lemma argument. |
