# Schur–Weyl duality and Haar integration in Lean

This library formalizes Schur–Weyl duality, Haar averaging, and Weingarten calculus,
with computed moments, quantum-learning, classical-shadow and stabilizer-purity
applications, and reusable circuit tools. The older vectorized magic-monotone
prototype is archived in [deferred/MagicMonotone](deferred/MagicMonotone/README.md).
The library uses the dependencies pinned in `lean-toolchain` and `lake-manifest.json`.

## Layout

| Location | Contents |
| --- | --- |
| `LeanHaar/` and `LeanHaar/TensorPower/` | Core tensor actions, matrix coordinates, swap and tensor-trace identities, vectorization, commutation, double centralizers, Schur–Weyl duality, Weingarten systems, and Haar integration. |
| [SchurWeyl.lean](LeanHaar/SchurWeyl.lean) | Assembly of the Schur–Weyl duality theorem, formerly `Main.lean`. |
| [Moments](LeanHaar/Moments) | `k1Moment`, `k2Moment`, and `k4Moment`, with matrix/trace corollaries in `TraceMoments`. |
| [Circuits](LeanHaar/Circuits) | Three modules for local gates, independent circuit moments and layer evaluation. |
| [ForPhyslib](LeanHaar/ForPhyslib) | POVM and matrix tensor-product laws intended for Physlib; no LeanHaar mathematics dependencies and not yet upstream. |
| [Applications](LeanHaar/Applications) | QML, ClassicalShadows and fourth-moment stabilizer purity, with their calculation-specific proofs. |
| [Examples](LeanHaar/Examples) | Standalone `UnitaryCommutant`, `PauliTwirling`, and `EulerAngleIntegral` examples. |
| [notebooks](notebooks) | The symbolic fourth-moment coefficient calculation. |
| `blueprint/` | The current mathematical blueprint. `blueprintv1/` is historical. |

The Euler-angle example is an unnormalized coordinate integral; it does not prove
an identification with Haar measure. The Bloch expression in the Pauli example
is not automatically a positive density matrix for every real coefficient vector.

## Build and imports

```sh
lake build
```

The default target checks all source modules plus the root umbrella.
The library glob includes every module under `LeanHaar`, so future files are not
silently omitted from the build. The existing CI runs this target.

Import everything with `import LeanHaar`, or select only the needed module:

```lean
import LeanHaar.TensorPower.Vectorization -- matrixVec and its inverse
import LeanHaar.SchurWeyl
import LeanHaar.Haar -- Haar measure and unitary density
import LeanHaar.Moment -- momentOp: matrix moments of unitary probability ensembles
import LeanHaar.Moments.k2Moment
import LeanHaar.Circuits.Layer
import LeanHaar.Applications.ClassicalShadows.SnapshotEnsemble -- Observation 58
import LeanHaar.Applications.ClassicalShadows.Observation59
```

The classical-shadow application has two calculation files. `SnapshotEnsemble` contains the
finite algebra of Observation 58. `Observation59` defines `haarShadow` from Physlib’s existing POVM effects and applies LeanHaar's `k2_moment` to evaluate
the channel, then proves the reconstructed shadow's Born-weighted Haar expectation
is the input state. Import `Observation59` for this complete Haar result.
The independent Pauli-shadow application is retired from the current scope and
remains in Git history. No generic protocol or reconstruction structure is added.

## Import migration

The former `ForMathlib` and `ForMathlibExamples` directories are removed; that
relocation preserved public declaration namespaces and mathematical statements.
The later classical-shadow consolidation and retirements are listed below.

| Former module prefix/path | Current location |
| --- | --- |
| `LeanHaar.PolyIndep` | `LeanHaar.PermutationCentralizer`; `monomial_coeff_zero_of_eval_zero` keeps its public global name. |
| `LeanHaar.Circuits.Register` | Use Mathlib's `finFunctionFinEquiv.symm` for register coordinates; the covering-layer theorem binds its gate permutation matrices locally. |
| `LeanHaar.Circuits.Schedule` | Use `(List.ofFn gates).reverse.prod`; circuit integration and append laws live in `LeanHaar.Circuits.Circuit`. |
| `LeanHaar.Circuits.Brickwork` | The periodic brickwork application is developed separately. Shared layer evaluation is in `LeanHaar.Circuits.Layer`; the active four-qubit calculation is in [Applications/MagicMonotone](LeanHaar/Applications/MagicMonotone). The older vectorized prototype is [archived](deferred/MagicMonotone/README.md). |
| `LeanHaar.Circuits.HaarMoment` | `LeanHaar.Moment`; the placed-Haar statements are unchanged, with the `momentOp` names below. |
| `LeanHaar.Circuits.IndependentMoments` | `LeanHaar.Circuits.Circuit`; independence is stated on ordinary List products. |
| `LeanHaar.Circuits.UnitaryTensor` / `LeanHaar.SupportingDocs.UnitaryTensor` | `LeanHaar.Circuits.LocalGate`; `localGate` constructs the local gate directly using Mathlib tensor/reindexing operations. |
| `LeanHaar.SupportingDocs.VectorizedHaar` | Use `LeanHaar.Moment` for matrix channels and placed-Haar laws. |
| `LeanHaar.SupportingDocs.Vectorization` | Vectorization and its entry/inner-product laws are in `LeanHaar.TensorPower.Vectorization`. `matrixVec` takes a matrix; first convert an abstract operator with `LinearMap.toMatrix b b`, where `b` is the standard tensor-product basis. Use `map_sum`/`map_smul` for linearity. |
| `LeanHaar.SupportingDocs.TensorPowerBasics` | Use Mathlib’s `map_one (permOp d)` and `permOp_mul` from `LeanHaar.TensorPower`; use Mathlib’s `LinearMap.trace_id` and the tensor basis for dimension calculations. |
| `LeanHaar.SupportingDocs.Swap` | `LeanHaar.TensorPower.Swap`; `𝔽` is a matrix, with entry, involution, trace and swap-trick laws. |
| `LeanHaar.TensorPower.Trace` | Use Physlib’s `Matrix.piProd` / `Matrix.trace_piProd` for matrix tensor products and traces, `LeanHaar.TensorPower.Swap` for swap contractions, and `LeanHaar.Moment` for matrix Haar averages. |
| `LeanHaar.SupportingDocs.TensorPowerTraces` | Use Mathlib’s `PiTensorProduct.map` for different factors and `diagAction` for repeated factors. Coordinate lemmas are in `LeanHaar.TensorPower.Matrix`; matrix tensor products/traces use Physlib’s `Matrix.piProd` / `Matrix.trace_piProd`, with swap contractions in `LeanHaar.TensorPower.Swap`. |
| `LeanHaar.SupportingDocs.HaarInvariance`, `LeanHaar.HaarInvariance` | Haar measure instances and continuous-function integrability are in `LeanHaar.Haar`; placed-Haar channel laws are in `LeanHaar.Moment`. |
| `LeanHaar.SupportingDocs.TraceContractions`, `LeanHaar.Applications.ClassicalShadows.TraceContractions` | Observation 58 uses Mathlib tensor maps and trace functionals directly in `LeanHaar.Applications.ClassicalShadows.SnapshotEnsemble`. |
| `LeanHaar.SupportingDocs.DepolarizingChannel`, `LeanHaar.Applications.ClassicalShadows.DepolarizingChannel` | Removed. Observation 59 is stated for physical states and no longer needs the inverse calculation. |
| `LeanHaar.SupportingDocs.HaarMomentBridge` | `LeanHaar.Moment`; `trace_mul_momentOp` gives trace/integral interchange on matrices. |
| `LeanHaar.SupportingDocs.HaarMoments` | Matrix trace/integral bridge in `LeanHaar.Moment`; first/second matrix corollaries in `LeanHaar.Moments.TraceMoments`; commutator trace integrals in `LeanHaar.Applications.QML.CommutatorMoments`. |
| `LeanHaar.SupportingDocs.RankOneCalculus` | Preserved with [deferred/MagicMonotone](deferred/MagicMonotone/README.md), outside the active library. |
| `LeanHaar.SupportingDocs.POVM` | `LeanHaar.ForPhyslib.POVM`; retained declaration names are unchanged. |
| `LeanHaar.Applications.ClassicalShadows.HaarShadow` | Import `LeanHaar.Applications.ClassicalShadows.Observation59` for `haarShadow` and `haarShadow_unbiased`; their names and formulas are unchanged. |
| `LeanHaar.Applications.ClassicalShadows.PauliShadow` | Retired from the current scope; available in Git history. |
| `LeanHaar.ForMathlib.*` | `LeanHaar.*`; `Main` becomes `SchurWeyl`. |
| `LeanHaar.ForMathlib.ForMathlibExamples.k1Moment/k2Moment/k4Moment` | `LeanHaar.Moments.k1Moment/k2Moment/k4Moment`. |
| `LeanHaar.ForMathlib.ForMathlibExamples.SupportingDocs.*` | `LeanHaar.SupportingDocs.*`, then onward as the `LeanHaar.SupportingDocs.*` rows above say. |
| `LeanHaar.ForMathlib.ForMathlibExamples.QML/ClassicalShadows/MagicMonotone.*` | `LeanHaar.Applications.QML/ClassicalShadows.*`; the fresh `LeanHaar.Applications.MagicMonotone` modules use matrix channels rather than the archived vectorized API. |

The unused `HilbertSpace` wrapper, `Example` smoke test, original wrapper-based
Schur example, and two duplicate Pauli-twirling implementations were retired.
Their history remains in Git. No forwarding modules preserve the old imports.

The abstract tensor space uses Mathlib’s `TensorPower ℂ k (Fin d → ℂ)`.
`permOp d` is the permutation representation, supplying both the operators and
the group-algebra action; use `permOp_tprod` and `toMatrix_permOp_apply` for
computation. Cycle counts use `σ.partition.parts.card`, including fixed points.

The moment API is `SchurWeyl.momentOp k μ : MatrixMap …` in `LeanHaar.Moment`,
with `[IsProbabilityMeasure μ]`; its Haar specialization is `momentOp k (haarProb d)`. The temporary `momentChannel`
name is now `momentOp`; `weingarten_momentChannel_haar` is `weingarten_moment_haar`.
Circuit averages use local bindings for products of `momentOp`; the temporary
`circuitChannel`/`circuitMoment` wrappers are retired.
The old abstract `momentOp O`, `actOn`, `momentMatrix` and their coordinate bridge
are retired. Convert an abstract input with `LinearMap.toMatrix b b O` when needed.
Import `LeanHaar.Applications.ClassicalShadows.Observation59` in place of
`UnitarySnapshots`.

The circuit API has one construction, `localGate`; the layer formula binds its permutation matrices locally.
Circuit averages are local products of the core `momentOp`, using Physlib's `MatrixMap`.
The Heisenberg convention is `U† O U`: a physical schedule A then B has channel
`M_A * M_B`, and `prod_momentOp_append` preserves this order.
`momentOp_circuit` identifies independent gate sampling with that product;
`prod_momentOp_apply` and `prod_momentOp_apply_entry` give its integral on arbitrary
matrix inputs. The channel is completely positive, unital and trace preserving.
See [the circuit guide](docs/Circuits.md) for sampling, layers and Choi/transfer views.

## Project notes

- [Module map and dependency diagrams](docs/ModuleMap.md)
- [Circuit API guide](docs/Circuits.md)
- [Definition inventory](DefsSummary.md)
- [Current cleanup and remaining work](TOOD.md)
- [Application dependency map and historical audits](Applications-dependencies.md)
- [Archived initial checklist](docs/history/InitialChecklist.md)

The blueprint still contains declaration references from earlier API versions;
checking the Lean build does not certify those references or the generated site.
