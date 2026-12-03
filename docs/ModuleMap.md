# LeanHaar module map

Current working-tree structure, 2026-12-03: **33 library modules**, plus the library
umbrella and test suite. The library proves Haar integration, supplies a small
circuit interface, and applies it to concrete calculations.

Read the overview first, then the section for the calculation you care about.
Arrows point **from a provider to a consumer**. The diagrams show selected mathematical
dependencies, including indirect ones; they are not exhaustive import graphs.
Every current module has a row below, with its purpose and reason for being present.

The library includes **three circuit modules**. ClassicalShadows uses Mathlib trace
functionals directly; Haar invariance lives beside Haar. Two MagicMonotone modules
connect stabilizer purity to fourth moments and independent Haar gate layers;
the [older implementation](../deferred/MagicMonotone/README.md) remains archived.
See [DefsSummary](../DefsSummary.md) for the current declaration inventory.
The [mathematical correctness checklist](MathematicalCorrectnessChecklist.md)
lists the author decisions to verify against these modules.

## The overall picture

```mermaid
flowchart TD
  T["Tensor operators and matrix coordinates"] --> S["Schur–Weyl duality"]
  T --> W["Weingarten linear algebra"]
  T --> H["Haar measure and unitary density"]
  S --> MC
  MC --> M["Evaluated moments: k = 1, 2, 4"]
  MC --> C["Reusable circuits and layers"]
  H --> MC["MatrixMap ensemble moments: Moment"]
  W --> MC
  M -->|"k = 1, 2"| TM["Matrix/trace corollaries: TraceMoments"]
  TM --> Q["QML calculations"]
  M --> CS["Haar classical shadows"]
  M -->|"k = 4"| SP["Stabilizer purity application"]
  C --> SP
```

The shared tensor, trace and integration tools support these paths. Mathlib supplies
the underlying algebra and analysis throughout. Physlib supplies states and POVMs
for the physical shadow model and quantum objects used by some standalone examples.
`Moment` supplies a Physlib-native `MatrixMap` for any finite unitary ensemble,
using `TensorPower/PiProd` to connect matrix tensor products to Schur–Weyl.
The abstract Schur–Weyl core and the Haar measure/density foundation remain
Mathlib-only. Evaluated moments, QML, Haar shadows and circuits all use the
same matrix moment operator, as does the stabilizer-purity application.

| Part | Owns | Boundary |
| --- | --- | --- |
| Core: `LeanHaar/` and `TensorPower/` | Tensor actions and their coordinates, swap and tensor-trace identities, centralizers, Gram systems and the actual Haar integral. | No application or circuit definitions. |
| `Moments/` | Evaluations of the core integral and their matrix/trace corollaries. | `TraceMoments` consumes k1/k2; the main moment files do not import it back. |
| `Circuits/` | Placed gates, independent circuits and covering-layer evaluation. | General parameters; no four-qubit paper notation. |
| `Applications/` | Protocols, observables and paper-specific formulas. | Uses shared results to establish the intended calculation. |
| `ForPhyslib/` | Local additions to Physlib’s POVM and matrix tensor-product APIs, intended for contribution upstream. | Depends on Physlib, not LeanHaar mathematics. |
| `Examples/` | Three independent demonstrations. | Not steps in the maintained Haar/application proof chain. |

## Core mathematics

The duality proof and the Gram-system construction are separate ingredients.
`Moment` combines Schur–Weyl duality, Haar measure and the Gram matrix for the genuine integral. `WeingartenInverse` adds
coefficient uniqueness in the range `k ≤ d`; general solvability does not need that bound.
Here, the diagonal action means applying the same arbitrary map to every tensor factor.

```mermaid
flowchart TD
  T["TensorPower"] --> M["TensorPower/Matrix"]
  T --> C["Commutation"]
  T --> D["DCT"]
  T --> P["PermutationCentralizer"]
  C --> S["SchurWeyl"]
  D --> S
  P --> S
  V["TensorPower/Vectorization"] --> W
  M --> W
  FP["ForPhyslib/PiProd"] --> SW["TensorPower/Swap"]
  M --> H
  W["Weingarten"]
  H["Haar: measure and unitary density"]
  S --> MC
  W --> I["WeingartenInverse"]
  M --> PP["TensorPower/PiProd"]
  PP --> MC["Moment: MatrixMap ensemble average"]
  H --> MC
  I --> MC
```

| Module | What it does | Why it is needed / where it is used |
| --- | --- | --- |
| [TensorPower](../LeanHaar/TensorPower.lean) | Defines the factor-permutation representation `permOp` and tensor powers of maps `diagAction` on Mathlib’s `TensorPower`. | Supplies the operators used throughout the library. Operator sets use Mathlib’s `Set.range` directly. |
| [TensorPower/Matrix](../LeanHaar/TensorPower/Matrix.lean) | Uses Mathlib’s standard tensor-product basis and `LinearMap.toMatrix` / `Matrix.toLin` to prove action entries; introduces no definitions. | Identifies abstract operators with matrices, including copy permutations, using only Mathlib. |
| [TensorPower/PiProd](../LeanHaar/TensorPower/PiProd.lean) | Identifies diagonal tensor actions with `Matrix.piProd` and transfers their commutation with copy-permutation matrices. | Physlib bridge used by Moment; imports Matrix and Commutation, while the abstract core remains Mathlib-only. |
| [TensorPower/Vectorization](../LeanHaar/TensorPower/Vectorization.lean) | Defines matrix row–column `matrixVec` for arbitrary finite row and column types, with its entry/inner-product laws. | Uses only Mathlib; supports Weingarten and the optional transfer/Choi views of circuit channels. |
| [TensorPower/Swap](../LeanHaar/TensorPower/Swap.lean) | Defines the two-copy swap matrix and proves its entries, involution, trace and swap trick. | Supports `k2Moment`, QML and shadows directly on matrices. It uses Physlib’s `Matrix.piProd` through `ForPhyslib/PiProd`, plus Mathlib. |
| [Commutation](../LeanHaar/Commutation.lean) | Proves permutations commute with applying the same map to every tensor factor. | Supplies the easy inclusions in the centralizer equalities and trace identities. |
| [PermutationCentralizer](../LeanHaar/PermutationCentralizer.lean) | Identifies operators commuting with permutations as combinations of diagonal tensor actions, without coordinates: tensor products of maps span all operators, and polarization rewrites their symmetrizations. | Provides the polynomial half of duality for all `d,k`. Its general lemmas (`MultilinearMap.polarization`, `PiTensorProduct.span_range_map_eq_top`, `PiTensorProduct.reindex_arrowCongr_map`, `PiTensorProduct.reindex_conj_map`) use only Mathlib notions. |
| [DCT](../LeanHaar/DCT.lean) | Proves the permutation algebra equals its double centralizer using Mathlib's semisimplicity and density results. | Turns the polynomial centralizer result into the opposite centralizer equality. Uses `(permOp d).asAlgebraHom` and `(permOp d).asModule` directly; the final proof constructs its commutant-linear map locally. |
| [SchurWeyl](../LeanHaar/SchurWeyl.lean) | Assembles `centralizer (Set.range (diagAction d k)) = span (Set.range (permOp d))`. | Identifies the possible invariant operators. It proves this equality, not a decomposition into irreducible representations. |
| [Weingarten](../LeanHaar/Weingarten.lean) | Proves the permutation trace bridge and Gram-system solvability by orthogonal projection, using shared vectorization. | Supplies the algebraic solvability and trace characterization used by `WeingartenInverse`. It does not define a Haar integral. |
| [WeingartenInverse](../LeanHaar/WeingartenInverse.lean) | Uses Mathlib’s `Matrix.gram` on vectorized permutation matrices and proves invertibility and unique inverse-Gram coefficients when `k ≤ d`; introduces no definitions. | Used by `k4Moment` and the general circuit moment formula. No pseudoinverse formula is supplied for the singular range. |
| [Haar](../LeanHaar/Haar.lean) | Names normalized Haar measure with the abbreviation `haarProb`, inherits Mathlib’s measurable/Borel structures, and proves its invariance/integrability laws; proves unitary density using the diagonal torus and SVD. | Mathlib-only foundation for averaging and for extending unitary commutation to all tensor-power endomorphisms. |
| [Moment](../LeanHaar/Moment.lean) | Defines `momentOp` as a Physlib `MatrixMap` (an integral of matrices); proves CP, normalization, convolution, independent sampling, trace duality, pushed-forward Haar laws and Haar Weingarten formulas. | Supplies the single moment operator and its transfer/Choi/adjoint views. The matrix Weingarten theorem follows directly from span membership and preserved permutation trace pairings. Evaluated moments, applications and circuits use this interface. |

`momentOp k μ X` averages `(U†)⊗k X U⊗k`, matching the observable convention
in QML, classical shadows and circuits. The measure instances live with `haarProb`;
Haar channel laws, including averages through unitary homomorphisms, live in `Moment`.

## Evaluated moments and shared support

`k` counts copies and `d` is the dimension being averaged. These modules evaluate
`momentOp k (haarProb d)` on arbitrary matrices; they do not introduce different Haar measures.

| Module | What it does | Why it is needed / where it is used |
| --- | --- | --- |
| [Moments/k1Moment](../LeanHaar/Moments/k1Moment.lean) | Proves the first-moment trace-over-dimension formula, with `[NeZero d]`. | Supplies first-moment corollaries in `TraceMoments`, hence QML. |
| [Moments/k2Moment](../LeanHaar/Moments/k2Moment.lean) | Evaluates the second moment as identity and swap terms, for `d ≥ 2`. | Supplies QML square moments and the shadow-channel calculation in Observation 59. |
| [Moments/k4Moment](../LeanHaar/Moments/k4Moment.lean) | Verifies the explicit fourth-order Weingarten coefficients and formula, for `4 ≤ d`. | Supplies `wgVal 4` for the two-qubit gates in the four-qubit stabilizer-purity calculation. |
| [Moments/TraceMoments](../LeanHaar/Moments/TraceMoments.lean) | Derives first/second matrix averages and contracted formulas, with identity/swap coefficients bound locally. | Public corollaries used by QML; uses k1/k2, Physlib tensor traces and the swap trick. |

`k2Moment` and `Moments/TraceMoments` use the matrix swap identities of
`TensorPower/Swap` and Physlib’s `Matrix.trace_piProd`.
Application-specific proof helpers live in the application folders.

### Concrete uses of the helper results

**Haar trace moments.** QML is currently the only application importing `Moments/TraceMoments`.
A separate use is the overlap of random projectors: take rank-one orthogonal projectors
`P,Q` and set `x(U) = Tr(U† P U Q)`. For `d ≥ 2`, the existing formulas give

$$
\mathbb E[x] = \frac{1}{d},\qquad
\mathbb E[x^2] = \frac{2}{d(d+1)}.
$$

Use `haar_integral_trace_conj P Q` for the mean. For the second moment, use
`haar_integral_trace_piProd_two P (Matrix.piProd fun _ : Fin 2 => Q)` and the identities
`P²=P`, `Q²=Q`, `Tr P=Tr Q=1`. This is a downstream specialization of the shared
theorems, not a second application already present in the repository. It needs no
QML cost, gradient, state-estimator or circuit definition.

## Reusable circuit machinery

The public construction `localGate` places gates for general circuit calculations.
Circuit averages are products of the core `momentOp`, with local bindings in statements.
Periodic circuits share `ringPairs` and `brickworkMoment` with the downstream
brickwork-design library.
A schedule is a finite family of ordered site embeddings. Mathematical
laws are kept with their objects and the covering-layer result.

```mermaid
flowchart TD
  Core["Moment: ensemble channels and Haar laws"] --> C["Circuit: products of moments"]
  L["LocalGate: localGate"] --> C["Circuit: products of moments"]
  C --> D["Layer: coverings and brickwork"]
```

| Module | What it does | Why it is needed |
| --- | --- | --- |
| [LocalGate](../LeanHaar/Circuits/LocalGate.lean) | Extends an ordered local unitary by identity, using Mathlib to preserve unitarity. | Gives the physical gate and its matrix entries without a separate register-coordinate API. |
| [Circuit](../LeanHaar/Circuits/Circuit.lean) | Proves product-measure semantics, append and trace-dual reversal for products of local `momentOp` channels. Channel properties come from `Moment` directly. | Every gate occurrence receives an independent sample, including repeated supports. |
| [Layer](../LeanHaar/Circuits/Layer.lean) | Proves disjoint-gate laws, factors layer copy permutations over sites, and evaluates covering layers from `Fin m × Fin s ≃ Fin n`. Defines periodic matchings `ringPairs` and their composed `brickworkMoment`. | Shares the Weingarten calculation across geometries, with gate permutation matrices bound locally as `P`; the expansion requires `k ≤ q ^ s`, while `layerPerm_eq_sitePiProd` holds for every `k`. |

Partial or overlapping schedules are valid circuits. Only the covering-layer formula
requires a partition and the stable-range bound. The physical product applying A
then B is `B * A`, acting on observables as `X ↦ (B * A)† X (B * A)`.
For independent gates, the average composes as `M_A * M_B`. The sampling and
order identities are proved for arbitrary input matrices. A channel is a linear map
on matrices; its transfer matrix and Choi matrix are distinct coordinate views,
provided by Physlib without additional channel definitions.

## Applications and their connection to Haar

### QML

```mermaid
flowchart LR
  K["k1Moment + k2Moment"] --> H["Moments/TraceMoments"]
  H --> C["CostFunction"]
  H --> G["QML/CommutatorMoments"]
  C --> A["Observation56"]
  C --> B["Observation57"]
  G --> B
```

| Module in `Applications/QML` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [CostFunction](../LeanHaar/Applications/QML/CostFunction.lean) | Defines the cost, derives its derivative along an inserted unitary rotation, and specializes shared Haar formulas to the cost. | Supplies the application vocabulary and moments used by both observations. |
| [CommutatorMoments](../LeanHaar/Applications/QML/CommutatorMoments.lean) | Evaluates the squared-commutator trace average. | Keeps Observation57's supporting calculation local; imports TraceMoments, not CostFunction or Observation57. |
| [Observation56](../LeanHaar/Applications/QML/Observation56.lean) | Specializes to qubit dimensions and a traceless observable. | Records the paper's cost mean and square-moment-difference formulas. |
| [Observation57](../LeanHaar/Applications/QML/Observation57.lean) | Computes nested independent Haar averages of the gradient expression. | Records the paper's gradient mean and square-moment-difference formulas. |

`hasDerivAt_cost_exp` derives the commutator expression by differentiating
`cost` along `UA exp(-itH) UB` at zero for Hermitian `H`. Observation 57 uses
a local integrand `g` and retains its arbitrary-matrix moment identities.
The variance-labelled results use ordinary complex squares, so the real-valued
probabilistic interpretation is additional work.

### Classical shadows

```mermaid
flowchart TD
  T["Mathlib tensor maps + trace"] --> F["SnapshotEnsemble<br/>finite algebra / Observation 58"]
  P["ForPhyslib/POVM"] --> O["Observation59<br/>Haar shadow, expected snapshot and unbiasedness"]
  K["k2Moment"] --> O
```

| Module in `Applications/ClassicalShadows` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [SnapshotEnsemble](../LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean) | Finite weighted measurement-channel algebra and Observation 58's tensor identities, using a locally bound estimator and Mathlib tensor maps and trace functionals. | Preserves the paper's finite identities. Despite the filename, there is no `SnapshotEnsemble` structure; weights and snapshots are explicit arguments. |
| [Observation59](../LeanHaar/Applications/ClassicalShadows/Observation59.lean) | Defines `haarShadow` from Physlib’s existing POVM effects, contracts the matrix `k2_moment` to evaluate the expected snapshot `(I + ρ)/(d + 1)` and shows reconstruction is unbiased. | Completes the Born-weighted Haar result for physical states when `d ≥ 2`. |

There is intentionally no arrow from Observation 58's finite tensor model to the Haar
proof: no formal identification between these two models is asserted. The finite
identities alone do not require positive normalized probabilities. The physical Haar
branch uses Physlib's `POVM.measure` and density states.

### Stabilizer purity (MagicMonotone)

```mermaid
flowchart LR
  M["Moment: trace duality"] --> S["StabilizerPurity: Pauli observable and average"]
  S --> F["FourQubit: independent Haar layers"]
  L["Circuits/Layer"] --> F
  K["k4Moment: wgVal 4"] --> F
```

| Module in `Applications/MagicMonotone` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [StabilizerPurity](../LeanHaar/Applications/MagicMonotone/StabilizerPurity.lean) | Defines `S(ρ) = 2⁻ⁿ ∑ₚ ‖Tr(Pₚρ)‖⁴` over phase-free Pauli words; proves nonnegativity, continuity and `∫ S(UρU†) dμ = Tr(ρ⊗4 momentOp 4 μ Q)` for Hermitian `ρ` and finite `μ`. | Gives the physical observable and connects it to the existing fourth moment, with `Q = 2⁻ⁿ ∑ₚ Pₚ⊗4` bound locally. |
| [FourQubit](../LeanHaar/Applications/MagicMonotone/FourQubit.lean) | Proves the purity integral for four independent Haar gates acting on `|0000⟩` and expands the two layer channels using `wgVal 4`. | Specializes shared circuit and moment results to `(0,1)(2,3)` followed by `(1,2)(3,0)`, using `ringPairs 2 0/1` and `brickworkMoment 2 4 2 2`, with no application definitions. |

The Pauli matrices come from Physlib. `stabilizerPurity` is one definition and
introduces no instances. For pure density matrices it is the stabilizer purity;
the same formula also makes sense on arbitrary matrices. The exact
two-layer scalar is **27401/120050**, proved for the actual four-gate Haar integral.
No logarithmic entropy or convergence theorem is proved.
The [five archived source files and older tests](../deferred/MagicMonotone/README.md)
remain outside the active build; their vectorized layer infrastructure is not required here.

## Physlib extensions, examples and checks

| Module | What it does | Why it is kept |
| --- | --- | --- |
| [ForPhyslib/PiProd](../LeanHaar/ForPhyslib/PiProd.lean) | Proves factorwise multiplication, identity and conjugate-transpose laws for Physlib’s `Matrix.piProd`. | Depends only on Physlib/Mathlib; used by the tensor-coordinate bridge and Moment and intended for Physlib contribution. |
| [ForPhyslib/POVM](../LeanHaar/ForPhyslib/POVM.lean) | Extends Physlib's existing POVM with unitary-basis measurement, the continuity of its effects and its Born trace formula. | Physical measurement support for `Observation59`; intended for Physlib, but not yet upstream. |
| [Examples/UnitaryCommutant](../LeanHaar/Examples/UnitaryCommutant.lean) | Proves the two-dimensional unitary commutant result through an irreducible representation. | Retains a distinct elementary Schur-lemma example; not used by core `SchurWeyl`. |
| [Examples/PauliTwirling](../LeanHaar/Examples/PauliTwirling.lean) | Computes a finite Pauli average of a Bloch-form matrix. | Retains the standalone finite-twirling example. It is neither the Haar theorem nor a Pauli-shadow protocol. |
| [Examples/EulerAngleIntegral](../LeanHaar/Examples/EulerAngleIntegral.lean) | Evaluates an unnormalized sine-weighted coordinate integral. | Retains the explicit integration example. Its measure is not proved equal to `haarProb`. |
| [LeanHaar.lean](../LeanHaar.lean) | Imports all library modules. | Provides a complete import and lets CI check module coverage. |
| [test/LeanHaarTest/Axioms](../test/LeanHaarTest/Axioms.lean) | Checks the reported axioms of the main theorem endpoints. | Guards their trusted assumptions; CI additionally audits every library/test declaration. |
| [test/LeanHaarTest/Circuits](../test/LeanHaarTest/Circuits.lean) | Tests conventions, gate placement, independent samples and layer laws. | Checks the circuit user interface and its semantics. |
| [test/LeanHaarTest/Moment](../test/LeanHaarTest/Moment.lean) | Tests matrix-channel chronology, independent sampling, degenerate cases, normalization and native CP comparisons; guards the new theorem axioms. | Checks the Physlib-facing channel interface used by evaluated moments and applications. |
| [test/LeanHaarTest/MagicMonotone](../test/LeanHaarTest/MagicMonotone.lean) | Checks one-qubit states including the T state, a Bell state, the full literal-gate channel, the endpoint’s literal schedule, and theorem axioms. | Guards purity normalization, the absolute-power convention and circuit geometry. |
| [test/LeanHaarTest.lean](../test/LeanHaarTest.lean) | Imports the configured test modules. | Gives `lake test` and the test axiom audit a complete root. |

The channel-mixture and depolarizing-channel contribution is deferred in the local Git
stash `future-physlib-cptpmap-2026-11-18` (`9ae6b1cf5bee`), outside the active library.
The POVM extension remains in use by classical shadows.

## File boundaries

The first/second matrix corollaries live in `Moments/TraceMoments` and the commutator
calculation in `QML/CommutatorMoments`. Rank-one sum calculus is deferred with
MagicMonotone. The matrix trace/integral bridge is in `Moment`;
vectorization entry/inner-product laws are beside `matrixVec` in `TensorPower/Vectorization`.

For further cleanup, use these boundaries:

- Put a construction and its supporting laws together; a helper theorem alone does
  not require a new module.
- Keep general gate placement, circuit composition and layer laws in `Circuits`; keep
  paper-specific formulas and parameters in the application.
- Keep elementary support independent of evaluated moments when the moment proofs
  themselves need it. Do not merge modules in a way that creates an import cycle.
- A new shared abstraction should simplify an actual consumer. Existing names for
  meaningful paper formulas can remain as small specializations.

These file boundaries are organizational choices, not a claim that each module
must stay separate forever. Remaining splits separate identifiable
mathematical subjects; merging them would mostly change file size and import scope.

For concrete calls to the circuit API, see [the circuit guide](Circuits.md).
For the current definition inventory, see [DefsSummary](../DefsSummary.md).
