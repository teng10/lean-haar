# Schur–Weyl duality and Haar integration in Lean

This library formalizes Schur–Weyl duality, Haar averaging, and Weingarten calculus,
with computed moments, quantum-learning and classical-shadow applications, and
reusable circuit tools. The magic-monotone application is temporarily preserved in
[deferred/MagicMonotone](deferred/MagicMonotone/README.md). The library uses the dependencies pinned in
`lean-toolchain` and `lake-manifest.json`.

## Layout

| Location | Contents |
| --- | --- |
| `LeanHaar/` and `LeanHaar/TensorPower/` | Core tensor actions, matrix coordinates, swap and tensor-trace identities, vectorization, commutation, double centralizers, Schur–Weyl duality, Weingarten systems, and Haar integration. |
| [SchurWeyl.lean](LeanHaar/SchurWeyl.lean) | Assembly of the Schur–Weyl duality theorem, formerly `Main.lean`. |
| [Moments](LeanHaar/Moments) | `k1Moment`, `k2Moment`, and `k4Moment`, with matrix/trace corollaries in `TraceMoments`. |
| [Circuits](LeanHaar/Circuits) | Five modules for local gates, vectorized conjugation, independent circuit moments, site permutations and layer evaluation. |
| [ForPhyslib](LeanHaar/ForPhyslib) | POVM and matrix tensor-product laws intended for Physlib; no LeanHaar mathematics dependencies and not yet upstream. |
| [Applications](LeanHaar/Applications) | QML and ClassicalShadows, with their calculation-specific helpers. |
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
import LeanHaar.TensorPower.Vectorization -- endVec and its inverse
import LeanHaar.SchurWeyl
import LeanHaar.Haar
import LeanHaar.Moments.k2Moment
import LeanHaar.Circuits.Layer
import LeanHaar.Applications.ClassicalShadows.SnapshotEnsemble -- Observation 58
import LeanHaar.Applications.ClassicalShadows.Observation59
```

The classical-shadow application has three calculation files. `SnapshotEnsemble` contains the
finite algebra of Observation 58. `UnitarySnapshots` defines `haarShadow` from Physlib’s existing POVM effects; `Observation59` applies LeanHaar's `k2_moment` to evaluate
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
| `LeanHaar.Circuits.Register` | Use Mathlib's `finFunctionFinEquiv.symm` for register coordinates; `Circuits.SitePermutation` supplies the site-permutation entry laws. |
| `LeanHaar.Circuits.Schedule` | Use `(List.ofFn gates).reverse.prod`; circuit integration and append laws live in `LeanHaar.Circuits.Circuit`. |
| `LeanHaar.Circuits.Brickwork` | The periodic brickwork application is developed separately. Shared layer evaluation is in `LeanHaar.Circuits.Layer`; the four-qubit calculation is preserved in [deferred/MagicMonotone](deferred/MagicMonotone/README.md). |
| `LeanHaar.Circuits.IndependentMoments` | `LeanHaar.Circuits.Circuit`; independence is stated on ordinary List products. |
| `LeanHaar.Circuits.UnitaryTensor` / `LeanHaar.SupportingDocs.UnitaryTensor` | `LeanHaar.Circuits.LocalGate`; `localGate` constructs the local gate directly using Mathlib tensor/reindexing operations. |
| `LeanHaar.SupportingDocs.VectorizedHaar` | Retained action and Haar results are in `LeanHaar.Circuits.HaarMoment`; the unused tensor-averaging route is retired. |
| `LeanHaar.SupportingDocs.Vectorization` | Vectorization and its entry/inner-product laws are in `LeanHaar.TensorPower.Vectorization`. The former `endVecEquiv` is now `endVec`; use `map_sum`/`map_smul` for linearity. |
| `LeanHaar.SupportingDocs.TensorPowerBasics` | `permOp_one` and `permOp_mul` are in `LeanHaar.TensorPower`; `trace_id_tensV` is in `LeanHaar.TensorPower.Matrix`. Names and statements are unchanged. |
| `LeanHaar.SupportingDocs.Swap` | `LeanHaar.TensorPower.Swap`; `𝔽` is a matrix, with entry, involution, trace and contraction laws. |
| `LeanHaar.SupportingDocs.TensorPowerTraces` | Use Mathlib’s `PiTensorProduct.map` for different factors and `diagAction` for repeated factors. Coordinate lemmas are in `LeanHaar.TensorPower.Matrix`; matrix tensor products/traces use Physlib’s `Matrix.piProd` / `Matrix.trace_piProd`, with swap contractions in `LeanHaar.TensorPower.Swap`. |
| `LeanHaar.SupportingDocs.HaarInvariance`, `LeanHaar.HaarInvariance` | Haar measure instances and continuous-function integrability are in `LeanHaar.Haar`; vectorized averaging laws are in `LeanHaar.Circuits.HaarMoment`. |
| `LeanHaar.SupportingDocs.TraceContractions`, `LeanHaar.Applications.ClassicalShadows.TraceContractions` | Observation 58 uses Mathlib tensor maps and trace functionals directly in `LeanHaar.Applications.ClassicalShadows.SnapshotEnsemble`. |
| `LeanHaar.SupportingDocs.DepolarizingChannel`, `LeanHaar.Applications.ClassicalShadows.DepolarizingChannel` | Removed. Observation 59 is stated for physical states and no longer needs the inverse calculation. |
| `LeanHaar.SupportingDocs.HaarMomentBridge` | `LeanHaar.Haar`; declaration names and statements are unchanged. |
| `LeanHaar.SupportingDocs.HaarMoments` | Matrix trace/integral bridge in `LeanHaar.Moment`; first/second matrix corollaries in `LeanHaar.Moments.TraceMoments`; commutator trace integrals in `LeanHaar.Applications.QML.CommutatorMoments`. |
| `LeanHaar.SupportingDocs.RankOneCalculus` | Preserved with [deferred/MagicMonotone](deferred/MagicMonotone/README.md), outside the active library. |
| `LeanHaar.SupportingDocs.POVM` | `LeanHaar.ForPhyslib.POVM`; retained declaration names are unchanged. |
| `LeanHaar.Applications.ClassicalShadows.HaarShadow` | Import `LeanHaar.Applications.ClassicalShadows.Observation59` for `haarShadow` and `haarShadow_unbiased`; their names and formulas are unchanged. |
| `LeanHaar.Applications.ClassicalShadows.PauliShadow` | Retired from the current scope; available in Git history. |
| `LeanHaar.ForMathlib.*` | `LeanHaar.*`; `Main` becomes `SchurWeyl`. |
| `LeanHaar.ForMathlib.ForMathlibExamples.k1Moment/k2Moment/k4Moment` | `LeanHaar.Moments.k1Moment/k2Moment/k4Moment`. |
| `LeanHaar.ForMathlib.ForMathlibExamples.SupportingDocs.*` | `LeanHaar.SupportingDocs.*`, then onward as the `LeanHaar.SupportingDocs.*` rows above say. |
| `LeanHaar.ForMathlib.ForMathlibExamples.QML/ClassicalShadows/MagicMonotone.*` | `LeanHaar.Applications.QML/ClassicalShadows.*`; MagicMonotone is deferred. |

The unused `HilbertSpace` wrapper, `Example` smoke test, original wrapper-based
Schur example, and two duplicate Pauli-twirling implementations were retired.
Their history remains in Git. No forwarding modules preserve the old imports.

The circuit API has four constructions: `localGate`, continuous `vecActOn`,
`circuitMoment` and `sitePerm`. Mathlib supplies register coordinates, products,
integrals and operator transport. The [circuit guide](docs/Circuits.md) gives examples.
The deferred MagicMonotone application specializes the shared layer theorem to four-qubit matchings.
`momentChannel`, `actOn` and `vecActOn` use the Heisenberg convention `U† O U`
(with tensor powers where appropriate). Hence `vecActOn` reverses multiplication;
a physical schedule A then B has moment `M_A * M_B`, and `circuitMoment_append`
uses that order. QML cost/gradient values and Haar moment formulas are unchanged.
`placeUnitary` and its `placeUnitary_*` lemmas are now `localGate` and `localGate_*`.
The entrywise integral theorem is `circuitMoment_endVec_apply` (formerly
`circuitChannel_entry`); sampled-action integrability is `integrable_vecActOn_circuit`
(formerly `integrable_circuitAction`). The coordinate factorization lemma
`circuitMoment_single_apply_of_equiv` is private proof support for the covering-layer formula.

## Project notes

- [Module map and dependency diagrams](docs/ModuleMap.md)
- [Circuit API guide](docs/Circuits.md)
- [Definition inventory](DefsSummary.md)
- [Current cleanup and remaining work](TOOD.md)
- [Application dependency map and historical audits](Applications-dependencies.md)
- [Archived initial checklist](docs/history/InitialChecklist.md)

The blueprint still contains declaration references from earlier API versions;
checking the Lean build does not certify those references or the generated site.
