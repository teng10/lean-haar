# Definition summary

Verified against the working tree on 2026-12-02: **32 library modules,
26 explicit definitions/abbreviations (22 public, 4 private), and
12 explicit instances**. Counts exclude the umbrella, deferred and external applications,
tests, dependencies, commented code, local notation, local `let` bindings and generated declarations.

This is an inventory of the current interfaces and their mathematical roles.
See [ModuleMap](docs/ModuleMap.md) for dependencies and
[ApplicationCleanupGuide](ApplicationCleanupGuide.md) for review criteria.
Implementation history and proposed work belong in review records.

For the core-definition review, exclude `Applications/` and `Examples/`, but include
reusable moments, circuits and Physlib support: **23 modules, 15 definitions/abbreviations
(11 public, 4 private), and 11 explicit instances**.

| Scope | Public definitions | Private helpers |
| --- | ---: | ---: |
| Root modules and `TensorPower/` | 7 | 1 |
| `Moments/` | 1 | 3 |
| `Circuits/` | 2 | 0 |
| `ForPhyslib/` | 1 | 0 |

The public names below identify objects in theorem statements or provide a reusable
interface. Some are deliberately named specializations of Mathlib, not new structure.
The four private names are proof conveniences, not mathematical primitives. Bases,
coordinate equivalences and circuit channels can remain local bindings where no
separate interface is needed.

## Core algebra and Haar integration

### TensorPower — 2 definitions

Source: [TensorPower.lean](LeanHaar/TensorPower.lean). Names are under `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `permOp` | Representation `σ ↦ Pσ`, sending `⊗ᵢ vᵢ` to `⊗ᵢ v(σ⁻¹(i))` on `TensorPower ℂ k (Fin d → ℂ)`. | Public: its multiplication/identity laws feed commutation and trace proofs; DCT actually uses the bundled `.asAlgebraHom` and `.asModule` interfaces. |
| `diagAction` | Monoid homomorphism `g ↦ g⊗k` on arbitrary endomorphisms. | Public: this is the diagonal family in Schur–Weyl and polarization. `→*` is appropriate because multiplication is preserved; addition generally is not, and scaling has degree `k`. |

The tensor space is Mathlib’s `TensorPower ℂ k (Fin d → ℂ)`.
The sets in the centralizer statements use `Set.range (permOp d)` and
`Set.range (diagAction d k)` directly.

### TensorPower/Matrix — no definitions

Source: [Matrix.lean](LeanHaar/TensorPower/Matrix.lean).

Coordinates use Mathlib’s standard tensor-product basis
`Basis.piTensorProduct (fun (_ : Fin k) => Pi.basisFun ℂ (Fin d))`.
Writing this basis as `b`, `LinearMap.toMatrix b b` converts an endomorphism to
its matrix, and `Matrix.toLin b b` gives the inverse. The module proves the
coordinate formulas for `permOp` and `diagAction`. Tensor products of different
maps use Mathlib’s `PiTensorProduct.map`; repeated maps use `diagAction`.

### TensorPower/Vectorization — 1 definition

Source: [Vectorization.lean](LeanHaar/TensorPower/Vectorization.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `endVec` | Linear equivalence `Matrix m n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × n)` for finite row and column types. | Public shared coordinate bridge: the inverse and linearity serve matrix/vector conversion, while the Euclidean inner product lets Gram and adjoint proofs use Hilbert–Schmidt geometry. |

The coordinates satisfy `endVec X (i,j) = X i j`, with inner product `Tr(X† Y)`.
Abstract operators are converted to matrices explicitly before vectorization. Mathlib's `Matrix.vec` uses a
different ordering, so substitution requires the appropriate reindexing.
`endVec.symm`, `map_sum` and `map_smul` provide the inverse and linearity interface.
This composes existing Mathlib equivalences; keeping its name fixes the shared
row–column convention. It vectorizes a matrix, not a channel. In `Moment`,
`transfer_endVec` proves `T(Φ) vec(X) = vec(Φ(X))`, and `choi_conj_endVec` proves
`J(X ↦ K X K†) = vec(K) vec(K)†` in Physlib's Choi convention.

### TensorPower/Swap — 1 definition

Source: [Swap.lean](LeanHaar/TensorPower/Swap.lean). `𝔽` and its entry/involution/trace
laws are in the root namespace; the tensor-product trace identity is under `SchurWeyl`.

| Name | Role |
| --- | --- |
| `𝔽` | Two-copy swap: `v ⊗ w ↦ w ⊗ v`, represented on configurations `Fin 2 → Fin d`. A named specialization of Mathlib's permutation matrix, kept public because identity/swap formulas and their trace contractions use this standard mathematical object. |

Tensor products of matrices use Physlib's `Matrix.piProd`; its trace is the product
of the factor traces. The swap trick is `Tr(𝔽 (A₀ ⊗ A₁)) = Tr(A₀ A₁)`. The name adds no structure; its justification is readable shared formulas and a focused set of laws.

### DCT — 1 private abbreviation

Source: [DCT.lean](LeanHaar/DCT.lean).

| Name | Role |
| --- | --- |
| `PermModule` | Private abbreviation for `(permOp d).asModule`, Mathlib's tensor space carrying the induced `ℂ[Sₖ]`-module structure. |

The proof uses `Representation.asAlgebraHom` for the group-algebra action.
Its semisimplicity and density helpers are private theorems. The final proof locally
constructs the endomorphism over the commutant needed for density.
`PermModule` is optional shorthand across these proof signatures, not a new
construction. Its private `abbrev` keeps the underlying Mathlib structure visible
to instance inference without exposing another public object.

### WeingartenInverse — 1 definition

Source: [WeingartenInverse.lean](LeanHaar/WeingartenInverse.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `weingartenGram` | `G[σ,π] = Tr(Pσ⁻¹ Pπ)`, indexed by pairs of permutations. | Public: solvability, invertibility, explicit fourth moments and covering-layer formulas all concern this matrix. Its inverse gives unique coefficients when `k ≤ d`. |

The right-hand side of the coefficient system is the trace pairing
`LinearMap.trace ℂ (TensorPower ℂ k (Fin d → ℂ)) (permOp d σ⁻¹ ∘ₗ O)`. Vectorized formulas express
the same pairing through `inner` and `endVec`.
`weingartenGram_eq_gram` identifies this named matrix with Mathlib's `Matrix.gram`,
so generic Gram theory is reused. The general entry-count theorem counts fixed
configurations; the cycle-count power formula is proved separately for `k = 4`.

### Haar — 1 definition

Source: [Haar.lean](LeanHaar/Haar.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `haarProb` | Mathlib Haar measure on `U(d)`, normalized on the whole compact group. | Public named sampling law. `Measure` fits integration and pushforward APIs; separate instances certify probability normalization and invariance. |

Haar also supplies regularity, right/inverse invariance and a named integrability
lemma for continuous complex-valued functions. Its unitary-density argument extends commutation from
unitary tensor powers to all endomorphism tensor powers. It uses only Mathlib.

### Moment — 1 definition

Source: [Moment.lean](LeanHaar/Moment.lean), namespace `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `momentOp` | `MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ` for a finite unitary measure `μ`; `X ↦ ∫ U, (U†)⊗k X U⊗k ∂μ`, an integral of matrices. | A completely positive linear map; probability normalization makes it unital and trace preserving. |

`MatrixMap` is Physlib's complex-linear-map interface, not a new channel type.
Bundling linearity is used by channel products, trace duality, transfer/Choi views
and complete-positivity statements. Complete positivity, unitality and trace preservation are proved separately.
The measure parameter supports both Haar and circuit ensembles without another
moment definition; the tensor-power matrix `V` stays a local `let`.

Complete positivity needs only a finite measure. Probability normalization gives
unitality, trace preservation and permutation fixation. Convolution reverses channel
composition; `momentOp_pi` identifies independent gate sampling with the product
of the gate moments. Haar specialization has permutation-span membership, inverse-Gram
coefficients for `k ≤ d`, absorption, idempotence and trace self-duality.
The same file proves absorption, idempotence and self-duality for Haar measures
pushed through continuous unitary homomorphisms, including local-gate placements.

Evaluated moments, QML, Haar shadows and circuits all use this matrix moment.
Only the proof of permutation-span membership transports the result of abstract
Schur–Weyl duality into matrix coordinates.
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

### Moments/TraceMoments — no definitions

Source: [TraceMoments.lean](LeanHaar/Moments/TraceMoments.lean).

The module derives matrix and trace corollaries from the first- and second-moment
theorems. The identity and swap coefficients of the tensor-square average are
theorem-local scalar bindings `a` and `b`. The first moment requires `[NeZero d]`;
the second-moment corollaries require only `[Fact (2 ≤ d)]`.

### Moments/k4Moment — 1 public and 3 private definitions

Source: [k4Moment.lean](LeanHaar/Moments/k4Moment.lean), namespace `SchurWeyl.K4`.

| Name | Role and scope |
| --- | --- |
| `ctIdx` (private) | Encodes `(4)`, `(3,1)`, `(2,2)`, `(2,1,1)`, `(1,1,1,1)` as `0,…,4` for the finite inversion tables. A proof encoding, not a public notion of cycle type; `ctIdx_lt` supplies its bound. |
| `Pden` (private) | `P(d) = (d−3)(d−2)(d−1)(d+1)(d+2)(d+3)`. Pure shorthand shared by the rational formula and denominator-nonvanishing proofs; no separate public meaning. |
| `wgNum` (private) | Selects one of five numerator polynomials by the cycle tag, separating finite counting from polynomial algebra. The natural-number/default-branch implementation is private proof machinery. |
| `wgVal` | Public formula `wgNum (ctIdx σ) d / (d² * Pden d)`. It is the object certified by `inv_weingartenGram_four` and used as the coefficient function in `k4_moment`, so a named definition is useful. |

Cycle counts, including fixed points, use Mathlib’s `σ.partition.parts.card`.
`k4_moment` states the matrix permutation sum directly, with coefficients
`∑σ wgVal d (π⁻¹σ) · Tr(Pσ⁻¹ X)`. Its proof uses the inverse-Gram formula.
The complex dimension argument permits polynomial/rational manipulation; natural
dimensions enter the Haar theorem. Lean division is total; the Haar identity is
proved under `4 ≤ d`. There are no other active library consumers of `wgVal`
outside this module. The three private helpers organize this particular proof;
their current usefulness does not make them indispensable to another proof route.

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
| `gradient` | `i * cost ρ [H, UA† O UA] UB`, the complex trace `i Tr(UB† [H, UA† O UA] UB ρ)`. | A gradient expression; identification with a parameterized-circuit derivative requires a separate theorem. |

Haar expectations use `haarProb` directly. The variance-labelled results are
complex square-moment differences; a probabilistic variance interpretation needs
real-valuedness and the corresponding integrability facts.

| Module with no definitions | Main role |
| --- | --- |
| [CommutatorMoments](LeanHaar/Applications/QML/CommutatorMoments.lean) | Squared-commutator trace integrals for Observation57. |
| [Observation56](LeanHaar/Applications/QML/Observation56.lean) | Cost mean and square-moment-difference identities. |
| [Observation57](LeanHaar/Applications/QML/Observation57.lean) | Gradient mean and square-moment-difference identities. |

## Classical shadows and Physlib support

### SnapshotEnsemble — 1 definition

Source: [SnapshotEnsemble.lean](LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean),
namespace `ClassicalShadows`. Inputs are explicit weights `w`, snapshots `S`, and,
where needed, bijectivity of the measurement map.

| Name | Type or operation |
| --- | --- |
| `measurementChannel` | Linear map `A ↦ ∑ x, w x • (Tr(A ∘ S x) • S x)`. |

The channel is a weighted sum of the linear maps `A ↦ Tr(A ∘ S x) • S x`,
constructed with Mathlib’s `LinearMap.smulRight`; linearity is inherited.
The estimator identities locally bind `M := LinearEquiv.ofBijective (measurementChannel w S) hM`
and `estimate x := Tr(O ∘ M.symm (S x))`.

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

### ForPhyslib/POVM — 1 definition

Source: [POVM.lean](LeanHaar/ForPhyslib/POVM.lean), namespace `POVM`.

| Name | Role |
| --- | --- |
| `unitaryBasis` | Public constructor for the existing Physlib `POVM` type, with effects `U† E_bb U` for computational-basis projectors `E_bb` and any finite basis index. It packages positivity and completeness, enabling the existing `POVM.measure` Born probabilities. |

The module extends Physlib using only its APIs. Effect-matrix, continuity and
Born trace lemmas support the shadow application. These are local contribution
candidates, not upstream Physlib declarations. This measurement construction is
independent of Haar averaging and belongs to the reusable Physlib-extension layer,
not to the algebraic Schur–Weyl core; classical shadows is its current consumer.

### Observation59 — 1 definition

Source: [Observation59.lean](LeanHaar/Applications/ClassicalShadows/Observation59.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `haarShadow` | Hermitian matrix `(d + 1) S(U,b) − I`. | Reconstructed sample; need not be positive and is not an `MState`. |

`POVM.unitaryBasis U` supplies the conditional measurement for each setting.
Physlib's `POVM.measure` supplies Born probabilities and `haarProb` supplies the
setting distribution. The snapshots are the existing POVM effects;
`POVM.measure_eq_trace` gives their Born trace formula directly.
`unitarySnapshotMoment_two` applies `k2_moment` to projector tensor squares and sums
over outcomes. The expected-snapshot formula `integral_bornWeighted_snapshots` and
Born-weighted unbiasedness follow under `[Fact (2 ≤ d)]`, stated for physical states
in Physlib types. The calculation pairs the matrix-valued second moment with
`ρ ⊗ E_ji` through the matrix trace. The finite tensor-of-endomorphisms
model in SnapshotEnsemble is not formally instantiated by this continuous Haar model.

## Reusable circuits

The four modules expose two constructions, `localGate` and `sitePerm`. They support
arbitrary register sizes, local dimensions and copy counts; circuit schedules have
uniform gate arity.

| Module | Public definition | Mathematical role |
| --- | --- | --- |
| [LocalGate](LeanHaar/Circuits/LocalGate.lean) | `localGate` | Public continuous homomorphism `U(qˢ) →ₜ* U(qⁿ)`: after regrouping coordinates, `U ↦ U ⊗ I`. Multiplication supports gate composition, and continuity supports measure pushforwards and Haar-image laws. |
| [Circuit](LeanHaar/Circuits/Circuit.lean) | — | Sampling, composition and duality laws. Statements bind the per-gate channel as `Φ` and use `(List.ofFn fun i => Φ (sites i)).prod`; neither needs another public definition. |
| [SitePermutation](LeanHaar/Circuits/SitePermutation.lean) | `sitePerm` | Public matrix family: independently permute the `k` copies at each physical site `j` by `g j`. These are the operators in the layer formula; their adjoint, multiplication and factorized trace laws form the interface. |
| [Layer](LeanHaar/Circuits/Layer.lean) | — | Disjoint-gate laws and the covering-layer Weingarten formula. |

For configurations `x,y`, `localGate` has entry
`U[x restricted to sites, y restricted to sites]` when their complementary coordinates
agree, and zero otherwise. `sitePerm` instead has entry one exactly when
`I[c,j] = J[(g j)⁻¹(c),j]` for every copy `c` and physical site `j`.
The first embeds a physical gate; the second rearranges copies of individual sites.
A constant `g` recovers the global copy-permutation matrix (`sitePerm_const`).

Coordinate regrouping stays local to `localGate` and `sitePerm`. Placement uses
Mathlib's `Unitary.map` to inherit the unitary-group laws. Site-permutation overlaps
follow from composition, adjoints and the trace formula. Coordinates use Mathlib's
`finFunctionFinEquiv`; site zero is the least significant digit. Local/global Haar
averages use `momentOp`. Circuits are completely positive, unital and trace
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
