# Definition summary

Verified against the working tree on 2026-12-04: **33 library modules,
22 explicit definitions (21 `def`, one `abbrev`, all public), and
6 explicit instances**. Counts exclude the umbrella, external applications,
tests, dependencies, commented code, local notation, local `let` bindings and generated declarations.

This is an inventory of the current interfaces and their mathematical roles.
See [ModuleMap](docs/ModuleMap.md) for dependencies and
[ApplicationCleanupGuide](ApplicationCleanupGuide.md) for review criteria.
Use the [mathematical correctness checklist](docs/MathematicalCorrectnessChecklist.md)
to review conventions, inferred structures, assumptions and the paper's claims.
Implementation history and proposed work belong in review records.

For the core-definition review, exclude `Applications/` and `Examples/`, but include
reusable moments, circuits and Physlib support: **22 modules,
11 definitions (all public), and 5 explicit instances**.

| Scope | Public definitions | Private definitions |
| --- | ---: | ---: |
| Root modules and `TensorPower/` | 6 | 0 |
| `Moments/` | 1 | 0 |
| `Circuits/` | 3 | 0 |
| `ForPhyslib/` | 1 | 0 |

The public names below identify objects in theorem statements or provide a reusable
interface. Some are deliberately named specializations of Mathlib, not new structure.
Bases, coordinate equivalences and circuit channels can remain local bindings where no
separate interface is needed.

## Core algebra and Haar integration

### TensorPower — 2 definitions

Source: [TensorPower.lean](LeanHaar/TensorPower.lean). Names are under `SchurWeyl`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `permOp` | Representation `σ ↦ Pσ`, sending `⊗ᵢ vᵢ` to `⊗ᵢ v(σ⁻¹(i))` on `TensorPower ℂ k (Fin d → ℂ)`. | Public: its multiplication/identity laws feed commutation and trace proofs; DCT actually uses the bundled `.asAlgebraHom` and `.asModule` interfaces. |
| `diagAction` | Monoid homomorphism `g ↦ g⊗k` on arbitrary endomorphisms of `Fin d → ℂ`. | Public: this is the diagonal family in Schur–Weyl and polarization. `→*` is appropriate because multiplication is preserved; addition generally is not, and scaling has degree `k`. |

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
| `matrixVec` | Linear equivalence `Matrix m n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × n)` for finite row and column types. | Public shared coordinate bridge: the inverse and linearity serve matrix/vector conversion, while the Euclidean inner product lets Gram and adjoint proofs use Hilbert–Schmidt geometry. |

The coordinates satisfy `matrixVec X (i,j) = X i j`, with inner product `Tr(X† Y)`.
Abstract operators are converted to matrices explicitly before vectorization. Mathlib's `Matrix.vec` uses a
different ordering, so substitution requires the appropriate reindexing.
`matrixVec.symm`, `map_sum` and `map_smul` provide the inverse and linearity interface.
This composes existing Mathlib equivalences; keeping its name fixes the shared
row–column convention. It vectorizes a matrix, not a channel. In `Moment`,
`transfer_matrixVec` proves `T(Φ) vec(X) = vec(Φ(X))`, and `choi_conj_matrixVec` proves
`J(X ↦ K X K†) = vec(K) vec(K)†` in Physlib's Choi convention.

### TensorPower/Swap — 1 definition

Source: [Swap.lean](LeanHaar/TensorPower/Swap.lean). `𝔽` and its entry/involution/trace
laws are in the root namespace; the tensor-product trace identity is under `SchurWeyl`.

| Name | Role |
| --- | --- |
| `𝔽` | Two-copy swap: `v ⊗ w ↦ w ⊗ v`, represented on configurations `Fin 2 → Fin d`. A named specialization of Mathlib's permutation matrix, kept public because identity/swap formulas and their trace contractions use this standard mathematical object. |

Tensor products of matrices use Physlib's `Matrix.piProd`; its trace is the product
of the factor traces. The swap trick is `Tr(𝔽 (A₀ ⊗ A₁)) = Tr(A₀ A₁)`. The name adds no structure; its justification is readable shared formulas and a focused set of laws.

### DCT — no definitions

Source: [DCT.lean](LeanHaar/DCT.lean).

The proof uses `(permOp d).asModule`, Mathlib's tensor space carrying the induced
`ℂ[Sₖ]`-module structure, and `Representation.asAlgebraHom` for the group-algebra action.
Mathlib supplies semisimplicity. The private density proof establishes finiteness
over the endomorphism ring locally. The final proof locally constructs the
endomorphism over the commutant needed for density.

### WeingartenInverse — no definitions

Source: [WeingartenInverse.lean](LeanHaar/WeingartenInverse.lean).

For copy-permutation matrices `P[d] σ`, statements use Mathlib's
`Matrix.gram ℂ (fun σ => matrixVec (P[d] σ))`, written with the file-local notation `G[d, k]`.
Its entries are the unnormalized trace pairings `G[d, k] σ π = Tr(P[d] σ⁻¹ * P[d] π)`.
The module proves the permutation-specific entry-count and independence results;
Mathlib's Gram theory supplies invertibility when `k ≤ d`.
The general entry theorem counts fixed configurations; the cycle-count power
formula is proved separately for `k = 4`.

The coefficient system is `G c = b`, with `bσ = Tr(Pσ⁻¹ O)`.
Its unique solution in the stable range is `G⁻¹ b`, used by the Haar expansion,
explicit fourth moment and covering-layer formulas.

### Haar — 1 abbreviation

Source: [Haar.lean](LeanHaar/Haar.lean).

| Name | Type or operation | Role |
| --- | --- | --- |
| `haarProb` | Mathlib Haar measure on `U(d)`, normalized on the whole compact group. | Public abbreviation for the sampling law. Mathlib supplies its Haar structure directly; project instances certify probability normalization and right/inverse invariance. |

The measurable space and Borel property are inherited from Mathlib’s matrix
and subtype instances. Compactness and unitary second countability are proved here;
the matrix second-countability fact is local to that proof.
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
The transfer/Choi/adjoint view lemmas use the existing matrix `matrixVec`; no new
basis, vectorization or channel structure is defined here.

### Core modules with no definitions

| Module | Main role |
| --- | --- |
| [TensorPower/PiProd](LeanHaar/TensorPower/PiProd.lean) | Bridge used by `Moment`, identifying diagonal actions with Physlib matrix tensor products and transferring commutation with copy-permutation matrices. |
| [ForPhyslib/PiProd](LeanHaar/ForPhyslib/PiProd.lean) | Generic multiplication, identity and conjugate-transpose laws for Physlib’s `Matrix.piProd`. |
| [Commutation](LeanHaar/Commutation.lean) | Permutation operators commute with diagonal tensor actions. |
| [PermutationCentralizer](LeanHaar/PermutationCentralizer.lean) | Polarization and tensor-map spanning show that the permutation centralizer lies in the diagonal span, for all dimensions and tensor degrees. |
| [SchurWeyl](LeanHaar/SchurWeyl.lean) | Centralizer equality between diagonal actions and the span of permutations. |
| [Weingarten](LeanHaar/Weingarten.lean) | Gram-system solvability and the permutation trace/inner-product bridge. |

## Evaluated moments

### Moments/TraceMoments — no definitions

Source: [TraceMoments.lean](LeanHaar/Moments/TraceMoments.lean).

The module derives matrix and trace corollaries from the first- and second-moment
theorems. The identity and swap coefficients of the tensor-square average are
theorem-local scalar bindings `a` and `b`. The first moment requires `[NeZero d]`;
the second-moment corollaries require only `[Fact (2 ≤ d)]`.

### Moments/k4Moment — 1 definition

Source: [k4Moment.lean](LeanHaar/Moments/k4Moment.lean), namespace `SchurWeyl.K4`.

| Name | Role and scope |
| --- | --- |
| `wgVal` | Public rational formula for the `k = 4` Weingarten function: five numerator polynomials (`d⁴−8d²+6`, `−d³+4d`, `d²+6`, `2d²−3`, `−5d` for cycle types `1⁴`, `2 1²`, `2²`, `3 1`, `4`) selected directly by `σ.cycleType`, over the denominator `d²(d²−1)(d²−4)(d²−9)`. It is the object certified by `inv_gram_permMatrix_four` and used as the coefficient function in `k4_moment`, so a named definition is useful. |

Cycle counts, including fixed points, use Mathlib’s `σ.partition.parts.card`.
`k4_moment` states the matrix permutation sum directly, with coefficients
`∑σ wgVal d (π⁻¹σ) · Tr(Pσ⁻¹ X)`. Its proof uses the inverse-Gram formula.
The complex dimension argument permits polynomial/rational manipulation; natural
dimensions enter the Haar theorem. Lean division is total; the Haar identity is
proved under `4 ≤ d`. `Applications/MagicMonotone/FourQubit` uses `wgVal 4`
to expand two layers of independent two-qubit Haar gates. The inversion proof groups permutations by their Mathlib
cycle type and number of cycles, using five concrete representatives bound locally.
One kernel-checked count table supplies the five representative identities.
`cycleType` omits fixed points; `partition.parts.card` includes them.

| Module with no definitions | Main role |
| --- | --- |
| [Moments/k1Moment](LeanHaar/Moments/k1Moment.lean) | First-moment trace-over-dimension formula, with `[NeZero d]`. |
| [Moments/k2Moment](LeanHaar/Moments/k2Moment.lean) | Second-moment identity/swap formula, with `[Fact (2 ≤ d)]`. |

## QML

### CostFunction — 1 definition

Source: [CostFunction.lean](LeanHaar/Applications/QML/CostFunction.lean), namespace `QML`.

| Name | Type or operation | Interpretation |
| --- | --- | --- |
| `cost` | Complex trace `Tr(U† O U ρ)`, equal by cyclicity to `Tr(U ρ U† O)`. | Cost expression for the unitary circuit. |

`hasDerivAt_cost_exp` derives `i Tr(UB† [H, UA† O UA] UB ρ)` as the real derivative
of `cost ρ O (UA exp(-itH) UB)` at `t = 0`, assuming Hermitian `H`.
Observation 57 binds this expression locally as `g`; its algebraic moment
identities hold for arbitrary matrices, without the Hermitian assumption.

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
where needed, bijectivity of the measurement map. The outcome type is finite;
`V` is not assumed finite-dimensional. Mathlib’s algebraic trace is zero when
`V` has no finite basis, so the physical interpretation concerns finite-dimensional spaces.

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
| `haarShadow` | Hermitian matrix `(d + 1) S(U,b) − I`, with `S(U,b) = U† E_bb U` the `POVM.unitaryBasis U` effect. | Reconstructed sample; need not be positive and is not an `MState`. |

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

The three modules expose `localGate`, `ringPairs` and `openLayer`. They support
arbitrary register sizes, local dimensions and copy counts; circuit schedules have
uniform gate arity.

| Module | Public definition | Mathematical role |
| --- | --- | --- |
| [LocalGate](LeanHaar/Circuits/LocalGate.lean) | `localGate` | Public continuous homomorphism `U(qˢ) →ₜ* U(qⁿ)`: after regrouping coordinates, `U ↦ U ⊗ I`. Multiplication supports gate composition, and continuity supports measure pushforwards and Haar-image laws. |
| [Circuit](LeanHaar/Circuits/Circuit.lean) | — | Sampling, composition and duality laws. Statements bind the per-gate channel as `Φ` and use `(List.ofFn fun i => Φ (sites i)).prod`; neither needs another public definition. |
| [Layer](LeanHaar/Circuits/Layer.lean) | `ringPairs`, `openLayer` | `ringPairs m t : Fin m × Fin 2 ≃ Fin (2*m)` sends `(g,j)` to `(2g+j+(t mod 2)) mod 2m` and specifies a full periodic matching. `openLayer m t : List (Fin (2*m) × Fin (2*m))` lists `(2g, 2g+1)` for `g < m` in even layers and `(2g+1, 2g+2)` for `g < m-1` in odd layers. Its pair supports are disjoint, and it equals the appropriate prefix of the periodic pair list. The full equivalence supports covering-layer factorization; the open list is geometric data, with conversion to gate embeddings left explicit. The module also proves disjoint-layer laws, copy-permutation factorization and the covering-layer Weingarten formula. |

For configurations `x,y`, `localGate` has entry
`U[x restricted to sites, y restricted to sites]` when their complementary coordinates
agree, and zero otherwise. Placement uses Mathlib's `Unitary.map` to inherit the
unitary-group laws. Coordinates use Mathlib's
`finFunctionFinEquiv`; site zero is the least significant digit. Local/global Haar
averages use `momentOp`. Circuits are completely positive, unital and trace
preserving. `MatrixMap.toMatrix` and `MatrixMap.choi_matrix` give their transfer
and Choi matrices directly; the channel itself needs no vectorization.

A covering layer is specified by `Fin m × Fin s ≃ Fin n`. Its Weingarten expansion
requires `k ≤ q ^ s`. Its statement binds `P σ` locally as the tensor product of
its gate permutation matrices, using `Matrix.piProd` and the restriction of
register configurations to each gate. General circuits need no covering or stable-range assumption:
partial, overlapping, repeated-support and empty schedules are allowed.

## Stabilizer purity

Source: [StabilizerPurity.lean](LeanHaar/Applications/MagicMonotone/StabilizerPurity.lean),
namespace `MagicMonotone`.

| Name | Type or operation | Role |
| --- | --- | --- |
| `stabilizerPurity` | Real-valued `S(ρ) = 2⁻ⁿ ∑ₚ ‖Tr(Pₚρ)‖⁴` on `2ⁿ × 2ⁿ` complex matrices. | The physical observable being averaged. The sum uses the `4ⁿ` phase-free Pauli words built from Physlib's identity, X, Y and Z. |

For pure density matrices this is stabilizer purity; the definition extends to
arbitrary matrices. It is nonnegative and continuous. For Hermitian `ρ`, Pauli
expectations are real and `integral_stabilizerPurity` proves
`∫ S(UρU†) dμ = Tr(ρ⊗4 momentOp 4 μ Q)`, where `Q = 2⁻ⁿ ∑ₚ Pₚ⊗4`.
The theorem needs a finite measure, not probability normalization; an expectation
interpretation additionally requires a probability measure.

[FourQubit.lean](LeanHaar/Applications/MagicMonotone/FourQubit.lean) introduces no
definitions or instances. It specializes to `|0000⟩`, four independent Haar `U(4)`
gates, and layers `(0,1)(2,3)` followed by `(1,2)(3,0)`. One theorem identifies
the sample integral with the composed fourth-moment channels; another expands
their locally bound product using `K4.wgVal 4`. The matchings are
`ringPairs 2 0` and `ringPairs 2 1`; permutations and the Pauli observable remain
local bindings. The four independent Haar gates send `|0000⟩` to a state with
expected stabilizer purity **27401/120050**, proved by trace factorization and
kernel-checked permutation sums. No logarithmic entropy or convergence theorem is asserted.

## Standalone examples

| Module | Definitions | Role and limits |
| --- | --- | --- |
| [UnitaryCommutant](LeanHaar/Examples/UnitaryCommutant.lean) | `stdRep` — 1 | Standard two-dimensional unitary representation `U ↦ (v ↦ U v)` of `U(2)` on `ℂ²`, for the standalone irreducibility/Schur-lemma proof. |
| [EulerAngleIntegral](LeanHaar/Examples/EulerAngleIntegral.lean) | `sigmaZ`, `U`, `U_dagger`, `haarIntegral` — 4 | Coordinate Pauli matrix `diag(1, −1)`, Euler-angle matrix `R_z(ω) R_y(θ) R_z(ϕ)`, its expanded adjoint, and the entrywise integral of `sin θ · f` over `ϕ, ω ∈ [0, 2π]`, `θ ∈ [0, π]`. The integral has mass `8π²`; identification with normalized Haar measure is not proved. |
| [PauliTwirling](LeanHaar/Examples/PauliTwirling.lean) | `pauliTwirl`, `blochState` — 2 | Four-Pauli conjugation average `ρ ↦ ¼(XρX + YρY + ZρZ + ρ)` and the real-parameter Bloch matrix `½(I + r_x X + r_y Y + r_z Z)`, using Physlib's Pauli matrices. The algebraic twirl theorem does not require the positivity condition for physical Bloch states. |

## Explicit instances — 6

This counts source-level `instance` declarations. It does not count inherited
instances or proof-local class witnesses. All six declarations prove properties
rather than choosing data. Tensor-space finite-dimensionality comes from Mathlib’s
`PiTensorProduct.finite`; measurable/Borel structures come from Mathlib’s matrix
and subtype instances. Matrix norm choices remain scoped to the declarations
that need them.

| Module | Instances | Role |
| --- | --- | --- |
| Haar | `instCompactSpaceUnitaryGroup`, `instSecondCountableUnitaryGroup` — 2 | Compactness and second countability for Haar integration. |
| Haar | `instIsProbabilityMeasureHaarProb` — 1 | Normalization of `haarProb`. |
| Haar | `instIsMulRightInvariantHaarProb`, `instIsInvInvariantHaarProb` — 2 | Right invariance and inversion invariance. Mathlib infers the Haar property, left invariance and regularity from the measure abbreviation. |
| Examples/UnitaryCommutant | Unnamed `Representation.IsIrreducible stdRep` instance — 1 | Supports the example's Schur-lemma argument. |
