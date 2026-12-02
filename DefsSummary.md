# Definition summary

Verified against the working tree on 2026-12-02: **33 library modules,
39 explicit definitions/abbreviations (33 public, 6 private), and
12 explicit instances**. Counts exclude the umbrella, deferred and external applications,
tests, dependencies, commented code, local notation, local `let` bindings and generated declarations.

This is an inventory of the current interfaces and their mathematical roles.
See [ModuleMap](docs/ModuleMap.md) for dependencies and
[ApplicationCleanupGuide](ApplicationCleanupGuide.md) for review criteria.
Implementation history and proposed work belong in review records.

## Core algebra and Haar integration

### TensorPower — 4 definitions/abbreviations

Source: [TensorPower.lean](LeanHaar/TensorPower.lean). Names are under `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `TensV` | Abbreviation for the `k`-fold tensor power of `Fin d → ℂ`. | Common state space for the core library. |
| `permAction` | Monoid homomorphism from copy permutations to linear equivalences. | Bundles the permutation action and its laws. |
| `permOp` | Underlying linear endomorphism of `permAction`. | Operator interface for spans, traces and moment formulas. |
| `diagAction` | Monoid homomorphism sending an endomorphism to its tensor power. | Applies the same map to all copies; generally not additive in that map. |

The sets in the centralizer statements use `Set.range (permOp d)` and
`Set.range (diagAction d k)` directly.

### TensorPower/Matrix — 1 definition

Source: [Matrix.lean](LeanHaar/TensorPower/Matrix.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `tensorBasis` | Standard tensor-product basis. | Fixes coordinates for the core tensor space. |

Coordinates use Mathlib’s `LinearMap.toMatrix` in `tensorBasis`; `Matrix.toLin`
converts a matrix back to an endomorphism. Tensor products of different maps use
Mathlib’s `PiTensorProduct.map`; repeated maps use `diagAction`.

### TensorPower/Vectorization — 1 definition

Source: [Vectorization.lean](LeanHaar/TensorPower/Vectorization.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `endVec` | Linear equivalence `Matrix m n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × n)` for finite row and column types. | Supplies vectorization, its inverse, and the trace/inner-product bridge. |

The coordinates satisfy `endVec X (i,j) = X i j`, with inner product `Tr(X† Y)`.
Abstract operators are converted to matrices explicitly before vectorization. Mathlib's `Matrix.vec` uses a
different ordering, so substitution requires the appropriate reindexing.
`endVec.symm`, `map_sum` and `map_smul` provide the inverse and linearity interface.

### TensorPower/Swap — 1 definition

Source: [Swap.lean](LeanHaar/TensorPower/Swap.lean). `𝔽` and its entry/involution/trace
laws are in the root namespace; tensor-product and partial-trace identities are under `SchurWeyl`.

| Name | Role |
| --- | --- |
| `𝔽` | Matrix of the coordinate swap on `Fin 2 → Fin d`, defined by Mathlib's permutation matrix. Its laws support the second moment and its trace contractions. |

Tensor products of matrices use Physlib's `Matrix.piProd`; its trace is the product
of the factor traces. The swap trick is `Tr(𝔽 (A₀ ⊗ A₁)) = Tr(A₀ A₁)`.

### DCT — 3 private definitions/abbreviations

Source: [DCT.lean](LeanHaar/DCT.lean).

| Name | Role |
| --- | --- |
| `permRep` | Converts `permAction` to Mathlib's representation interface for Maschke and density. |
| `PermModule` | Abbreviation for the group-algebra module supplied by `permRep.asModule`. |
| `doubleCentralizerToEndEndModule` | Turns a double-centralizer element into an endomorphism over the commutant. |

The proof uses `Representation.asAlgebraHom` for the group-algebra action.
Its semisimplicity and density helpers are private theorems.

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
| `actOn` | Heisenberg conjugation `(U†)⊗k O U⊗k`. | The integrand's operator action. |
| `momentMatrix` | Entrywise integral of the conjugated operator's matrix. | Implements integration in finite-dimensional coordinates. |
| `momentOp` | Ordinary function from operators to their Haar averages. | Abstract Haar average obtained from `momentMatrix` by the inverse coordinate equivalence; related to `momentChannel` by its coordinate bridge. |

Haar also supplies regularity, right/inverse invariance and integrability of
continuous functions. The action reverses products: applying `U`, then `W` to
an observable gives `actOn O (U * W)`.

### Moment — 1 definition

Source: [Moment.lean](LeanHaar/Moment.lean), namespace `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `momentChannel` | `MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ` for a finite unitary measure `μ`; `X ↦ ∫ U, (U†)⊗k X U⊗k ∂μ`, an integral of matrices. | A completely positive linear map; probability normalization makes it unital and trace preserving. |

Complete positivity needs only a finite measure. Probability normalization gives
unitality, trace preservation and permutation fixation. Convolution reverses channel
composition; `momentChannel_pi` identifies independent gate sampling with the product
of the gate moments. Haar specialization has permutation-span membership, inverse-Gram
coefficients for `k ≤ d`, absorption, idempotence and trace self-duality.
The same file proves absorption, idempotence and self-duality for Haar measures
pushed through continuous unitary homomorphisms, including local-gate placements.

`momentChannel_eq_momentOp` identifies the Haar specialization with the existing
operator moment in tensor-basis coordinates. Evaluated moments, QML, Haar shadows
and circuits all use the matrix channel.
The transfer/Choi/adjoint view lemmas use the existing matrix `endVec`; no new
basis, vectorization or channel structure is defined here.

### Core modules with no definitions

| Module | Main role |
| --- | --- |
| [TensorPower/PiProd](LeanHaar/TensorPower/PiProd.lean) | Bridge used by `Moment`, identifying diagonal actions with Physlib matrix tensor products and transferring commutation with copy-permutation matrices. |
| [ForPhyslib/PiProd](LeanHaar/ForPhyslib/PiProd.lean) | Generic multiplication, identity and conjugate-transpose laws for Physlib’s `Matrix.piProd`. |
| [Commutation](LeanHaar/Commutation.lean) | Permutation operators commute with diagonal tensor actions. |
| [SchurWeyl](LeanHaar/SchurWeyl.lean) | Centralizer equality between diagonal actions and the span of permutations. |
| [Weingarten](LeanHaar/Weingarten.lean) | Gram-system solvability and the permutation trace/inner-product bridge. |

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

### Moments/k4Moment — 2 public and 3 private definitions

Source: [k4Moment.lean](LeanHaar/Moments/k4Moment.lean), namespace `SchurWeyl.K4`.

| Name | Role and scope |
| --- | --- |
| `numCyc` | Number of cycles of a permutation of four elements, including fixed points; uses its cycle type. |
| `ctIdx` (private) | Natural-number encoding of the five cycle types. |
| `Pden` (private) | Polynomial denominator factor in the fourth-order rational formula. |
| `wgNum` (private) | Numerator selected by a natural-number cycle tag; other tags use its default branch. |
| `wgVal` | Explicit fourth-order Weingarten rational formula. |

`k4_moment` states the matrix permutation sum directly, with coefficients
`∑σ wgVal d (π⁻¹σ) · Tr(Pσ⁻¹ X)`. Its proof uses the inverse-Gram formula.
Lean division is total; the Haar identity is proved under `4 ≤ d`.

| Module with no definitions | Main role |
| --- | --- |
| [Moments/k1Moment](LeanHaar/Moments/k1Moment.lean) | First-moment trace-over-dimension formula, with `[NeZero d]`. |
| [Moments/k2Moment](LeanHaar/Moments/k2Moment.lean) | Second-moment identity/swap formula, with `[Fact (2 ≤ d)]`. |

## QML

### CostFunction — 2 definitions

Source: [CostFunction.lean](LeanHaar/Applications/QML/CostFunction.lean), namespace `QML`.

| Name | Type or operation | Interpretation |
| --- | --- | --- |
| `cost` | Complex trace `Tr(U† O U ρ)`, equal by cyclicity to `Tr(U ρ U† O)`. | Cost expression for the unitary circuit. |
| `gradient` | Complex trace `i Tr(UB† [H, UA† O UA] UB ρ)` for a circuit split into `UA`, `UB`. | A gradient expression; identification with a parameterized-circuit derivative requires a separate theorem. |

Haar expectations use `haarProb` directly. The variance-labelled results are
complex square-moment differences; a probabilistic variance interpretation needs
real-valuedness and the corresponding integrability facts.

| Module with no definitions | Main role |
| --- | --- |
| [CommutatorMoments](LeanHaar/Applications/QML/CommutatorMoments.lean) | Squared-commutator trace integrals for Observation57. |
| [Observation56](LeanHaar/Applications/QML/Observation56.lean) | Cost mean and square-moment-difference identities. |
| [Observation57](LeanHaar/Applications/QML/Observation57.lean) | Gradient mean and square-moment-difference identities. |

## Classical shadows and Physlib support

### SnapshotEnsemble — 2 definitions

Source: [SnapshotEnsemble.lean](LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean),
namespace `ClassicalShadows`. Inputs are explicit weights `w`, snapshots `S`, and,
where needed, bijectivity of the measurement map.

| Name | Type or operation |
| --- | --- |
| `measurementChannel` | Linear map `A ↦ ∑ x, w x • (Tr(A ∘ S x) • S x)`. |
| `observableEstimator` | Trace pairing of an observable with `M⁻¹(S x)`, where `M⁻¹` is `(LinearEquiv.ofBijective _ hM).symm`. |

Observation 58 uses Mathlib's tensor maps directly. Applying the trace functional
`X ↦ Tr(ρ X)` to the first factor gives the second-moment identity; applying the
three functionals `Tr(ρ ·)`, `Tr(B ·)`, `Tr(B ·)`, with `B = M⁻¹(O)`, gives the
third-moment identity. These are tensors of endomorphisms, with no identification
with operators on a tensor-product state space assumed.

The inputs need not be probabilities or positive operators. For a physical interpretation
with effects `Fₓ = wₓ Sₓ`, positivity and completeness `∑ₓ Fₓ = I` matter;
`∑ₓ wₓ = 1` alone is insufficient. Trace-pairing symmetry of the channel and its
inverse is proved in this module. Its square-moment identities do not by themselves
assert a probabilistic variance theorem.
`sum_smul_invChannel_eq` and `sum_mul_observableEstimator_eq` provide algebraic
reconstruction and observable-mean identities under bijectivity.

### UnitarySnapshots — 1 definition

Source: [UnitarySnapshots.lean](LeanHaar/Applications/ClassicalShadows/UnitarySnapshots.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `haarShadow` | Hermitian matrix `(d + 1) S(U,b) − I`. | Reconstructed sample; need not be positive and is not an `MState`. |

`POVM.unitaryBasis U` supplies the conditional measurement for each setting.
Physlib's `POVM.measure` supplies Born probabilities and `haarProb` supplies the
setting distribution. The snapshots are the existing POVM effects;
`POVM.measure_eq_trace` gives their Born trace formula directly. This module
defines only the reconstruction and imports no computed moment formula.

### ForPhyslib/POVM — 1 definition

Source: [POVM.lean](LeanHaar/ForPhyslib/POVM.lean), namespace `POVM`.

| Name | Role |
| --- | --- |
| `unitaryBasis` | POVM of a unitarily rotated orthonormal basis, for any finite index type. |

The module extends Physlib using only its APIs. Effect-matrix, continuity and
Born trace lemmas support the shadow application. These are local contribution
candidates, not upstream Physlib declarations.

### Observation59 — no definitions

Source: [Observation59.lean](LeanHaar/Applications/ClassicalShadows/Observation59.lean).

`unitarySnapshotMoment_two` applies `k2_moment` to projector tensor squares and sums
over outcomes. The expected-snapshot formula `integral_bornWeighted_snapshots` and
Born-weighted unbiasedness follow under `[Fact (2 ≤ d)]`, stated for physical states
in Physlib types. The calculation contracts the matrix-valued second moment with
`ρ` using the scalar linear-functional interface. The finite tensor-of-endomorphisms
model in SnapshotEnsemble is not formally instantiated by this continuous Haar model.

## Reusable circuits

The four modules expose three constructions. All are on arbitrary register sizes,
local dimensions and copy counts; circuit schedules have uniform gate arity.

| Module | Public definition | Mathematical role |
| --- | --- | --- |
| [LocalGate](LeanHaar/Circuits/LocalGate.lean) | `localGate` | Continuous homomorphism extending a local unitary by identity on the complementary configurations. |
| [Circuit](LeanHaar/Circuits/Circuit.lean) | `circuitChannel` | Physlib `MatrixMap`: product of local Heisenberg Haar channels in schedule order, proved equal to the independently sampled physical circuit channel. |
| [SitePermutation](LeanHaar/Circuits/SitePermutation.lean) | `sitePerm` | Matrix of site-wise copy permutations used in the layer formula and trace factorization. |
| [Layer](LeanHaar/Circuits/Layer.lean) | — | Disjoint-gate laws and the covering-layer Weingarten formula. |

Coordinate regrouping stays local to `localGate` and `sitePerm`. Placement uses
Mathlib's `Unitary.map` to inherit the unitary-group laws. Site-permutation overlaps
follow from composition, adjoints and the trace formula. Coordinates use Mathlib's
`finFunctionFinEquiv`; site zero is the least significant digit. Local/global Haar
averages use `momentChannel`. Circuits are completely positive, unital and trace
preserving. `MatrixMap.toMatrix` and `MatrixMap.choi_matrix` give their transfer
and Choi matrices directly; the channel itself needs no vectorization.

A covering layer is specified by `Fin m × Fin s ≃ Fin n`. Its Weingarten expansion
requires `k ≤ q ^ s`. General circuits need no covering or stable-range assumption:
partial, overlapping, repeated-support and empty schedules are allowed.

## Standalone examples

| Module | Definitions | Role and limits |
| --- | --- | --- |
| [UnitaryCommutant](LeanHaar/Examples/UnitaryCommutant.lean) | `stdRep` — 1 | Standard two-dimensional unitary representation for the standalone irreducibility/Schur-lemma proof. |
| [EulerAngleIntegral](LeanHaar/Examples/EulerAngleIntegral.lean) | `sigmaZ`, `U`, `U_dagger`, `haarIntegral` — 4 | Coordinate Pauli matrix, Euler-angle matrix formula, expanded adjoint and angular integral. The integral has mass `8π²`; identification with normalized Haar measure is not proved. |
| [PauliTwirling](LeanHaar/Examples/PauliTwirling.lean) | `pauliTwirl`, `blochState` — 2 | Four-Pauli conjugation average and a real-parameter Bloch matrix, using Physlib's Pauli matrices. The algebraic twirl theorem does not require the positivity condition for physical Bloch states. |

## Explicit instances — 12

This counts source-level `instance` declarations, including the two local DCT
instances. It does not count inferred instances or proof-local `letI` bindings.
Tensor-space finite-dimensionality comes from Mathlib’s `PiTensorProduct.finite`.

| Module | Instances | Role |
| --- | --- | --- |
| DCT | `neZero_card_perm`, `permModule_finite_over_endRing` — 2, local | Maschke characteristic condition and finiteness for density. |
| Haar | `instCompactSpaceUnitaryGroup`, `instSecondCountableMatrix`, `instSecondCountableUnitaryGroup`, `instMeasurableSpaceUnitaryGroup`, `instBorelSpaceUnitaryGroup` — 5 | Topological and measurable structure for integration on the unitary group. |
| Haar | `instIsProbabilityMeasureHaarProb` — 1 | Normalization of `haarProb`. |
| Haar | `instIsHaarMeasureHaarProb`, `instIsMulRightInvariantHaarProb`, `instIsInvInvariantHaarProb` — 3 | Haar structure, right invariance and inversion invariance. Mathlib infers left invariance and inner regularity. |
| Examples/UnitaryCommutant | Unnamed `Representation.IsIrreducible stdRep` instance — 1 | Supports the example's Schur-lemma argument. |

## Deferred application

The [MagicMonotone sources and application tests](deferred/MagicMonotone/README.md)
are preserved outside the active library while the core interfaces are reviewed.
They are excluded from the counts and active build/audit above.
