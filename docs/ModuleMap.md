# LeanHaar module map

Current working-tree structure, 2026-11-29: **40 library modules**, plus the library
umbrella and test suite. The library proves Haar integration, supplies a small
circuit interface, and applies it to concrete calculations. The standalone
brickwork package owns its protocol and sector analysis. It lives in the ignored
`applications/brickwork` directory and is not included in repository commits.

Read the overview first, then the section for the calculation you care about.
Arrows point **from a provider to a consumer**. The diagrams show selected mathematical
dependencies, including indirect ones; they are not exhaustive import graphs.
Every current module has a row below, with its purpose and reason for being present.

The library includes **three SupportingDocs modules** and **five circuit modules**.
See [DefsSummary](../DefsSummary.md) for the current declaration inventory.

## The overall picture

```mermaid
flowchart TD
  T["Tensor operators and matrix coordinates"] --> S["Schur–Weyl duality"]
  T --> W["Weingarten linear algebra"]
  S --> H["Haar averaging: momentOp"]
  W --> H
  H --> M["Evaluated moments: k = 1, 2, 4"]
  H --> C["Reusable circuits and layers"]
  M -->|"k = 1, 2"| TM["Matrix/trace corollaries: TraceMoments"]
  TM --> Q["QML calculations"]
  M --> CS["Haar classical shadows"]
  M --> MM["Four-qubit magic calculation"]
  C --> MM
```

The shared tensor, trace and integration tools support these paths. Mathlib supplies
the underlying algebra and analysis throughout. Physlib supplies states and POVMs
for the physical shadow model and quantum objects used by some standalone examples.

| Part | Owns | Boundary |
| --- | --- | --- |
| Core: `LeanHaar/` and `TensorPower/` | Tensor actions and their coordinates, swap and tensor-trace identities, centralizers, Gram systems and the actual Haar integral. | No application or circuit definitions. |
| `Moments/` | Evaluations of the core integral and their matrix/trace corollaries. | `TraceMoments` consumes k1/k2; the main moment files do not import it back. |
| `SupportingDocs/` | Shared trace contractions, integration facts and algebraic channels. | No application or evaluated-moment imports; application-owned helpers live with their consumers. |
| `Circuits/` | Placed gates, independent circuits, site permutations and covering-layer evaluation. | General parameters; no four-qubit paper notation. |
| `Applications/` | Protocols, observables and paper-specific formulas. | Uses shared results to establish the intended calculation. |
| `ForPhyslib/` | Local additions to Physlib's POVM API, intended for contribution upstream. | Depends on Physlib, not LeanHaar mathematics. |
| `Examples/` | Three independent demonstrations. | Not steps in the maintained Haar/application proof chain. |

## Core mathematics

The duality proof and the Gram-system construction are separate ingredients.
`Haar` brings them together for the genuine integral. `WeingartenInverse` adds
coefficient uniqueness in the range `k ≤ d`; general solvability does not need that bound.
Here, the diagonal action means applying the same arbitrary map to every tensor factor.

```mermaid
flowchart TD
  T["TensorPower"] --> M["TensorPower/Matrix"]
  T --> C["Commutation"]
  M --> D["DCT"]
  M --> P["PermutationCentralizer"]
  C --> S["SchurWeyl"]
  D --> S
  P --> S
  M --> V["TensorPower/Vectorization"]
  M --> SW["TensorPower/Swap"]
  SW --> TR["TensorPower/Trace"]
  M --> H
  V --> W["Weingarten"]
  S --> H["Haar"]
  W --> H
  W --> I["WeingartenInverse"]
```

| Module | What it does | Why it is needed / where it is used |
| --- | --- | --- |
| [TensorPower](../LeanHaar/TensorPower.lean) | Defines `TensV`, factor permutations (`permAction`, `permOp`) and tensor powers of maps (`diagAction`). | Supplies the operators used throughout the library. Optional GL/unitary wrappers remain commented out. |
| [TensorPower/Matrix](../LeanHaar/TensorPower/Matrix.lean) | Defines the tensor basis and `toEndMatrix`; gives basic conversion laws, action entries and the trace of the identity. Also defines tensor products of matrices (`tensorOp`, `tensorPow`) with their entries and composition law. | Gives centralizer proofs, integration and vectorization a common coordinate system. `Haar` states the action on tensor products with these operators. |
| [TensorPower/Vectorization](../LeanHaar/TensorPower/Vectorization.lean) | Defines the single `endVec` linear equivalence and its entry/inner-product laws. | Provides vectorization and its inverse without importing Weingarten theory; used by Weingarten and the circuit API. |
| [TensorPower/Swap](../LeanHaar/TensorPower/Swap.lean) | Defines the two-factor swap and proves its entries, composition and traces. | Keeps the two-copy theory used by `k2Moment`, tensor trace calculations and two-copy sectors together. It imports no Haar or Weingarten module. |
| [TensorPower/Trace](../LeanHaar/TensorPower/Trace.lean) | Traces of tensor products and tensor powers, the swap contraction, contraction of identity/swap combinations, and matrix conjugation `conjBy`. | Converts core operators into the matrix calculations used by `Moments/TraceMoments`, QML and shadows. It imports no Haar module. |
| [Commutation](../LeanHaar/Commutation.lean) | Proves permutations commute with applying the same map to every tensor factor. | Supplies the easy inclusions in the centralizer equalities and trace identities. |
| [PermutationCentralizer](../LeanHaar/PermutationCentralizer.lean) | Proves monomial coefficient independence, then identifies operators commuting with permutations as combinations of diagonal tensor actions. | Provides the polynomial half of duality for all `d,k`. Includes the former `PolyIndep` theorem under its unchanged public name. |
| [DCT](../LeanHaar/DCT.lean) | Proves the permutation algebra equals its double centralizer using Mathlib's semisimplicity and density results. | Turns the polynomial centralizer result into the opposite centralizer equality. Representation adapters stay private. |
| [SchurWeyl](../LeanHaar/SchurWeyl.lean) | Assembles `centralizer(diagImage) = span(permImage)`. | Identifies the possible invariant operators. It proves this equality, not a decomposition into irreducible representations. |
| [Weingarten](../LeanHaar/Weingarten.lean) | Proves the permutation trace bridge and Gram-system solvability by orthogonal projection, using shared vectorization. | Supplies the algebraic coefficients and trace characterization later used by `Haar`. It does not define a Haar integral. |
| [WeingartenInverse](../LeanHaar/WeingartenInverse.lean) | Provides the Weingarten Gram matrix, its invertibility and unique inverse-Gram coefficients when `k ≤ d`. | Used by `k4Moment` and the general circuit moment formula. No pseudoinverse formula is supplied for the singular range. |
| [Haar](../LeanHaar/Haar.lean) | Defines `haarProb`, `actOn` and `momentOp`; proves the action on tensor products of matrices, invariance, permutation decomposition and trace/integral interchange. | Connects the algebraic calculation to actual Haar averaging. Also contains the argument upgrading unitary commutation to the condition needed by duality. |

## Evaluated moments and shared support

`k` counts copies and `d` is the dimension being averaged. These modules evaluate
the existing `momentOp`; they do not introduce different Haar measures.

| Module | What it does | Why it is needed / where it is used |
| --- | --- | --- |
| [Moments/k1Moment](../LeanHaar/Moments/k1Moment.lean) | Proves the first-moment trace-over-dimension formula, with `[NeZero d]`. | Supplies first-moment corollaries in `TraceMoments`, hence QML. |
| [Moments/k2Moment](../LeanHaar/Moments/k2Moment.lean) | Evaluates the second moment as identity and swap terms, for `d ≥ 2`. | Supplies QML square moments, the shadow-channel calculation in Observation 59, and two-copy sector formulas. |
| [Moments/k4Moment](../LeanHaar/Moments/k4Moment.lean) | Verifies the explicit fourth-order Weingarten coefficients and formula, for `4 ≤ d`. | Supplies the weights of the magic calculation, including two-qubit gates with `d = 4`. |
| [Moments/TraceMoments](../LeanHaar/Moments/TraceMoments.lean) | Derives first/second matrix averages, identity/swap coefficients and contracted formulas. | Public corollaries used by QML; imports k1/k2 and tensor traces without changing the main moment files. |

The three support modules provide trace-contraction, invariance and channel facts.
`k2Moment` uses the swap identities of `TensorPower/Swap`. The downstream matrix
corollaries in `Moments/TraceMoments` use the trace formulas of `TensorPower/Trace`.
Application-specific proof helpers live in the application folders.

| Module in `SupportingDocs` | What it does | Why it is needed / where it is used |
| --- | --- | --- |
| [HaarInvariance](../LeanHaar/SupportingDocs/HaarInvariance.lean) | Haar regularity, right/inverse invariance and integration of continuous group actions. | Justifies changes of Haar variables and the projection laws used by circuits, QML and shadows. |
| [TraceContractions](../LeanHaar/SupportingDocs/TraceContractions.lean) | Bundled trace contractions on formal tensors of endomorphisms. | Expresses Observation 58's finite second/third tensor identities. Its carrier differs from the operators on `TensV` in `TensorPower/Trace`. |
| [DepolarizingChannel](../LeanHaar/SupportingDocs/DepolarizingChannel.lean) | An algebraic trace-plus-identity linear map and its inverse/equivalence. | Supplies inverse laws after Observation 59 evaluates the Haar channel. It is not a bundled CPTP channel. |

### Concrete uses of the helper results

**Haar trace moments.** QML is currently the only application importing `Moments/TraceMoments`.
A separate use is the overlap of random projectors: take rank-one orthogonal projectors
`P,Q` and set `x(U) = Tr(U P U† Q)`. For `d ≥ 2`, the existing formulas give

$$
\mathbb E[x] = \frac{1}{d},\qquad
\mathbb E[x^2] = \frac{2}{d(d+1)}.
$$

Use `haar_integral_trace_conj P Q` for the mean. For the second moment, use
`haar_integral_trace_comp_actOn_tensorPow_two P (tensorPow d 2 Q)` and the identities
`P²=P`, `Q²=Q`, `Tr P=Tr Q=1`. This is a downstream specialization of the shared
theorems, not a second application already present in the repository. It needs no
QML cost, gradient, state-estimator or circuit definition.

**Rank-one composition.** `MagicMonotone/RankOneCalculus` supports Equation24.
Its mathematics is the general composition of finite-rank expansions. If

$$
A=\sum_{s,p} C_{sp}|a_s\rangle\langle b_p|,\qquad
B=\sum_{g,t} D_{gt}|u_g\rangle\langle v_t|,
$$

then `sumRankOne_comp_sumRankOne_kernel a b C u v D` gives

$$
AB=\sum_{s,t}(CGD)_{st}|a_s\rangle\langle v_t|,
\qquad G_{pg}=\langle b_p,u_g\rangle.
$$

The overlap matrix `G` is essential for nonorthogonal families. No basis, independence,
Haar measure or qubit assumption is required. This same operation applies to finite-rank
kernels or products of projections expressed in ket-bra form. The file supplies two
composition theorems using Mathlib's `rankOne`, not a new operator structure.

## Reusable circuit machinery

Four public constructions serve both applications. The library adds no circuit
structure: a schedule is a finite family of ordered site embeddings. Mathematical
laws are kept with their objects and the covering-layer result.

```mermaid
flowchart TD
  Core["Core Haar + vectorization"] --> H["HaarMoment: vecActOn"]
  L["LocalGate: placeUnitary"] --> C["Circuit: circuitMoment"]
  H --> C
  P["SitePermutation: sitePerm"] --> D["Layer: covering-layer formula"]
  C --> D
  D --> M["Application: MagicMonotone"]
  D --> B["Local application: BrickworkDesign"]
```

| Module | What it does | Why it is needed |
| --- | --- | --- |
| [LocalGate](../LeanHaar/Circuits/LocalGate.lean) | Extends an ordered local unitary by identity on complementary configurations. | Gives the physical gate and its matrix entries without a separate register-coordinate API. |
| [HaarMoment](../LeanHaar/Circuits/HaarMoment.lean) | Bundles `vecActOn`; proves its core bridge, adjoint and Haar-integral Weingarten formula. | Supplies continuous conjugation for integration and ties it to `momentOp`. Haar averages use ordinary integrals. |
| [Circuit](../LeanHaar/Circuits/Circuit.lean) | Defines `circuitMoment` and proves product-measure semantics, append, adjoint and global-Haar absorption. | Every gate occurrence receives an independent sample, including repeated supports. |
| [SitePermutation](../LeanHaar/Circuits/SitePermutation.lean) | Builds site-wise copy permutations and factors overlaps into local Gram entries. | Supplies the operators in covering-layer evaluation, using Mathlib permutation matrices. |
| [Layer](../LeanHaar/Circuits/Layer.lean) | Proves disjoint-gate laws and evaluates covering layers from `Fin m × Fin s ≃ Fin n`. | Shares the Weingarten calculation across geometries; the expansion requires `k ≤ q ^ s`. |

Partial or overlapping schedules are valid circuits. Only the covering-layer formula
requires a partition and the stable-range bound. The physical product applying A
then B is `B * A`; the Heisenberg average is its adjoint. The sampling and order
identities are proved for arbitrary input operators.

The brickwork application owns `ringPairs`,
its depth-indexed schedule and moment, sector projectors, stochastic coefficients
and parity laws. Its eight geometry/sector modules are described in the
application map. No library or library
test module imports that package.

## Applications and their connection to Haar

The separate `applications/brickwork` project proves finite-probability and ordinary-spin mixing results, sector reduction and conditional CP bounds. The physical mixing transfer remains open. Its module map distinguishes proved results from that remaining step.

### QML

```mermaid
flowchart LR
  K["k1Moment + k2Moment"] --> H["Moments/TraceMoments"]
  H --> C["CostFunction"]
  H --> G["QML/CommutatorMoments"]
  I["HaarInvariance"] --> G
  C --> A["Observation56"]
  C --> B["Observation57"]
  G --> B
```

| Module in `Applications/QML` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [CostFunction](../LeanHaar/Applications/QML/CostFunction.lean) | Defines the cost and gradient expression and specializes shared Haar formulas to the cost. | Supplies the application vocabulary and moments used by both observations. |
| [CommutatorMoments](../LeanHaar/Applications/QML/CommutatorMoments.lean) | Evaluates the inverse-conjugation and squared-commutator trace average. | Keeps Observation57's supporting calculation local; imports TraceMoments and HaarInvariance, not CostFunction or Observation57. |
| [Observation56](../LeanHaar/Applications/QML/Observation56.lean) | Specializes to qubit dimensions and a traceless observable. | Records the paper's cost mean and square-moment-difference formulas. |
| [Observation57](../LeanHaar/Applications/QML/Observation57.lean) | Computes nested independent Haar averages of the gradient expression. | Records the paper's gradient mean and square-moment-difference formulas. |

The gradient is a defined expression; differentiation is not formalized here.
The variance-labelled results use ordinary complex squares, so the real-valued
probabilistic interpretation is additional work.

### Classical shadows

```mermaid
flowchart TD
  T["TraceContractions"] --> F["SnapshotEnsemble<br/>finite algebra / Observation 58"]
  P["ForPhyslib/POVM"] --> U["UnitarySnapshots<br/>physical Haar protocol"]
  U --> O["Observation59<br/>channel formula and unbiasedness"]
  K["k2Moment"] --> O
  A["Haar invariance and<br/>algebraic channel inverse"] --> O
```

| Module in `Applications/ClassicalShadows` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [SnapshotEnsemble](../LeanHaar/Applications/ClassicalShadows/SnapshotEnsemble.lean) | Finite weighted measurement-channel algebra and Observation 58's tensor-contraction identities. | Preserves the paper's finite identities. Despite the filename, there is no `SnapshotEnsemble` structure; weights and snapshots are explicit arguments. |
| [UnitarySnapshots](../LeanHaar/Applications/ClassicalShadows/UnitarySnapshots.lean) | Defines recorded projectors, the Haar measurement channel and `haarShadow`; identifies trace weights with Physlib Born probabilities. | Specifies the actual experiment and connects its snapshots to the core conjugation orbit before evaluating a moment. |
| [Observation59](../LeanHaar/Applications/ClassicalShadows/Observation59.lean) | Uses `k2_moment` to evaluate the actual Haar channel, prove its inverse laws and show reconstruction is unbiased. | Completes the Born-weighted Haar result for physical states when `d ≥ 2`. |

There is intentionally no arrow from Observation 58's finite tensor model to the Haar
proof: no formal identification between these two models is asserted. The finite
identities alone do not require positive normalized probabilities. The physical Haar
branch uses Physlib's `POVM.measure` and density states.

### Magic monotone calculation

```mermaid
flowchart TD
  K["k4Moment"] --> B["Magic/BrickworkLayers<br/>explicit four-qubit layer sums"]
  P["Circuits/SitePermutation"] --> B
  B --> E["Magic/Equation24<br/>compose and contract the sums"]
  R["Magic/RankOneCalculus"] --> E
  E --> H["Magic/HaarLayers<br/>identify sums with circuit averages"]
  C["Circuits/Layer"] --> H
  K --> S["Magic/SingleGateMoment<br/>single-gate paper formula"]
```

| Module in `Applications/MagicMonotone` | What it does | Why it is needed / connection |
| --- | --- | --- |
| [SingleGateMoment](../LeanHaar/Applications/MagicMonotone/SingleGateMoment.lean) | States the explicit fourth-moment ket-bra formula and connects it directly to core `k4_moment` for `4 ≤ d`. | Gives the single-gate paper notation its core meaning through `vecMomentOp_endVec`. |
| [BrickworkLayers](../LeanHaar/Applications/MagicMonotone/BrickworkLayers.lean) | Specializes site permutations to four qubits; defines the explicit A/B sums and evaluates overlaps. | Supplies the paper's concrete operators and coefficients using shared site-permutation and fourth-moment results. |
| [RankOneCalculus](../LeanHaar/Applications/MagicMonotone/RankOneCalculus.lean) | Composes finite sums of rank-one operators and collects kernel coefficients. | Local proof support for Equation24 using Mathlib's rankOne; no new definitions or application-result imports. |
| [Equation24](../LeanHaar/Applications/MagicMonotone/Equation24.lean) | Composes the explicit layer sums and collects the interlayer kernel. | Applies general rank-one calculus to establish the paper's algebraic equations. |
| [HaarLayers](../LeanHaar/Applications/MagicMonotone/HaarLayers.lean) | Specializes shared circuit results to prove that these sums average four independent two-qubit Haar gates. | Gives the algebraic equations their physical Haar meaning, for arbitrary input operators, with the Heisenberg order preserved. |

`Circuits/Layer` owns the geometry-independent covering-layer evaluation. `MagicMonotone/BrickworkLayers`
owns the explicit four-qubit formulas. Their connection is a theorem in `HaarLayers`,
not a second implementation of random-circuit averaging. The final scalar magic
monotone has not yet been evaluated.

## Physlib extensions, examples and checks

| Module | What it does | Why it is kept |
| --- | --- | --- |
| [ForPhyslib/POVM](../LeanHaar/ForPhyslib/POVM.lean) | Extends Physlib's existing POVM with unitary-basis measurement, the continuity of its effects and its Born trace formula. | Shared physical measurement support for `UnitarySnapshots` and `Observation59`; intended for Physlib, but not yet upstream. |
| [Examples/UnitaryCommutant](../LeanHaar/Examples/UnitaryCommutant.lean) | Proves the two-dimensional unitary commutant result through an irreducible representation. | Retains a distinct elementary Schur-lemma example; not used by core `SchurWeyl`. |
| [Examples/PauliTwirling](../LeanHaar/Examples/PauliTwirling.lean) | Computes a finite Pauli average of a Bloch-form matrix. | Retains the standalone finite-twirling example. It is neither the Haar theorem nor a Pauli-shadow protocol. |
| [Examples/EulerAngleIntegral](../LeanHaar/Examples/EulerAngleIntegral.lean) | Evaluates an unnormalized sine-weighted coordinate integral. | Retains the explicit integration example. Its measure is not proved equal to `haarProb`. |
| [LeanHaar.lean](../LeanHaar.lean) | Imports all library modules. | Provides a complete import and lets CI check module coverage. |
| [test/LeanHaarTest/Axioms](../test/LeanHaarTest/Axioms.lean) | Checks the reported axioms of the main theorem endpoints. | Guards their trusted assumptions; CI additionally audits every library/test declaration. |
| [test/LeanHaarTest/Circuits](../test/LeanHaarTest/Circuits.lean) | Tests conventions, gate placement, independent samples, layer laws and the four-qubit connection. | Checks the circuit user interface and its semantics. |
| [test/LeanHaarTest.lean](../test/LeanHaarTest.lean) | Imports the configured test modules. | Gives `lake test` and the test axiom audit a complete root. |

The channel-mixture and depolarizing-channel contribution is deferred in the local Git
stash `future-physlib-cptpmap-2026-11-18` (`9ae6b1cf5bee`), outside the active library.
The POVM extension and the algebraic inverse in `SupportingDocs/DepolarizingChannel`
remain in use by classical shadows.

## File boundaries

The first/second matrix corollaries live in `Moments/TraceMoments`, the commutator
calculation in `QML/CommutatorMoments`, and rank-one sum calculus in
`MagicMonotone/RankOneCalculus`. The general trace/integral bridge is in `Haar`;
vectorization entry/inner-product laws are beside `endVec` in `TensorPower/Vectorization`.

For further cleanup, use these boundaries:

- Put a construction and its supporting laws together; a helper theorem alone does
  not require a new module.
- Keep general register, gate, schedule and layer operations in `Circuits`; keep
  paper-specific formulas and parameters in the application.
- Keep elementary support independent of evaluated moments when the moment proofs
  themselves need it. Do not merge modules in a way that creates an import cycle.
- A new shared abstraction should simplify an actual consumer. Existing names for
  meaningful paper formulas can remain as small specializations.

The three support files and five circuit files are organizational choices, not a
claim that each must stay separate forever. Remaining splits separate identifiable
mathematical subjects; merging them would mostly change file size and import scope.

For concrete calls to the circuit API, see [the circuit guide](Circuits.md).
For definition-by-definition decisions, see [DefsSummary](../DefsSummary.md).

The planned periodic brickwork 2-design proof has its own application overview, including the blueprint, implementation milestones and literature survey. Its spin mixing theorem is proved; the wall/quantum transfer remains.
