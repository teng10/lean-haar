# Schur–Weyl duality and Haar integration in Lean

This library formalizes Schur–Weyl duality, Haar averaging, and Weingarten calculus,
with computed moments, quantum-learning, classical-shadow and stabilizer-purity
applications, and reusable circuit tools.
The library uses the dependencies pinned in `lean-toolchain` and `lake-manifest.json`.

## Formalized scope

| Part | Current result |
| --- | --- |
| Schur–Weyl duality | The commutant equality for all natural dimensions `d` and tensor powers `k`; no irreducible-representation decomposition. |
| Weingarten calculus | Solvability for all `d,k`; inverse-Gram formulas and coefficient uniqueness for `k ≤ d`. No pseudoinverse formula for the singular range. |
| Evaluated moments | `k1_moment` assumes `[NeZero d]`; `k2_moment` assumes `[Fact (2 ≤ d)]`; `k4_moment` assumes `4 ≤ d`. |
| QML | Haar means and algebraic square-moment differences of the cost and commutator trace expressions. The commutator expression is derived as the cost derivative along an inserted unitary rotation with Hermitian generator; a real-valued statistical variance interpretation is not proved. |
| Classical shadows | Observation 58 gives finite weighted algebraic identities. Observation 59 evaluates the Haar measurement channel and proves Born-weighted reconstruction is unbiased for physical states when `2 ≤ d`; no concentration or sample-complexity result. |
| Circuits | Product-Haar semantics for schedules, disjoint-layer laws, and covering-layer Weingarten evaluation for `k ≤ q ^ s` (`s` sites per gate). No design-convergence bound. |
| Magic monotones | Fourth-moment stabilizer-purity identity and exact four-qubit two-layer Haar expectation `27401/120050`; no logarithmic entropy or convergence theorem. |

## Layout

| Location | Contents |
| --- | --- |
| `LeanHaar/` and `LeanHaar/TensorPower/` | Core tensor actions, matrix coordinates, swap and tensor-trace identities, vectorization, commutation, double centralizers, Schur–Weyl duality, Weingarten systems, and Haar integration. |
| [SchurWeyl.lean](LeanHaar/SchurWeyl.lean) | Assembly of the Schur–Weyl duality theorem. |
| [Moments](LeanHaar/Moments) | `k1Moment`, `k2Moment`, and `k4Moment`, with matrix/trace corollaries in `TraceMoments`. |
| [Circuits](LeanHaar/Circuits) | Three modules for local gates, independent circuit moments and layer evaluation. |
| [ForPhyslib](LeanHaar/ForPhyslib) | POVM and matrix tensor-product laws intended for Physlib; no LeanHaar mathematics dependencies and not yet upstream. |
| [Applications](LeanHaar/Applications) | QML, ClassicalShadows and fourth-moment stabilizer purity, with their calculation-specific proofs. |
| [Examples](LeanHaar/Examples) | Standalone `UnitaryCommutant`, `PauliTwirling`, and `EulerAngleIntegral` examples. |
| [notebooks](notebooks) | The symbolic fourth-moment coefficient calculation. |
| `blueprint/` | The mathematical blueprint. |

The Euler-angle example is an unnormalized coordinate integral; it does not prove
an identification with Haar measure. The Bloch expression in the Pauli example
is not automatically a positive density matrix for every real coefficient vector.

## Build and imports

With [elan](https://github.com/leanprover/elan) installed, use the committed
`lean-toolchain` and `lake-manifest.json`:

```sh
lake exe cache get
lake build
lake test
lake exe checkdecls blueprint/lean_decls
```

The default target checks all source modules plus the root umbrella.
The library glob includes every module under `LeanHaar`, so future files are not
silently omitted from the build. CI also checks the library/test umbrellas and
audits declaration axioms; `lake test` alone is not the full CI safety check.
Keep the manifest when reproducing a build; run `lake update` in this checkout
only when intentionally updating dependencies.

Import everything with `import LeanHaar`, or select only the needed module:

```lean
import LeanHaar.TensorPower.Vectorization -- matrixVec and its inverse
import LeanHaar.SchurWeyl
import LeanHaar.Haar -- Haar measure and unitary density
import LeanHaar.Moment -- momentOp: matrix moments of unitary probability ensembles
import LeanHaar.WeingartenInverse
import LeanHaar.Moments.k2Moment
import LeanHaar.Circuits.Layer
import LeanHaar.Applications.ClassicalShadows.SnapshotEnsemble -- Observation 58
import LeanHaar.Applications.ClassicalShadows.Observation59
```

The classical-shadow application has two calculation files. `SnapshotEnsemble` contains the
finite algebra of Observation 58. `Observation59` defines `haarShadow` from Physlib’s existing POVM effects and applies LeanHaar's `k2_moment` to evaluate
the channel, then proves the reconstructed shadow's Born-weighted Haar expectation
is the input state. Import `Observation59` for this complete Haar result.
The library has no generic protocol or reconstruction structure.

## Use as a dependency

Pin a published commit in the downstream project's `lakefile.toml`:

```toml
[[require]]
name = "LeanHaar"
git = "https://github.com/teng10/lean-haar.git"
rev = "REPLACE_WITH_PUBLISHED_40_CHARACTER_COMMIT_SHA"
```

The value above is a placeholder, not a published release identifier. Choose a
commit containing the code you need, copy its `lean-toolchain`, then run
`lake update`, `lake exe cache get`, and `lake build` in the downstream project.
Commit the resulting downstream `lake-manifest.json`; any other direct Mathlib
or Physlib dependencies must agree with LeanHaar's pinned revisions.

## API conventions

The abstract tensor space uses Mathlib’s `TensorPower ℂ k (Fin d → ℂ)`.
`permOp d` is the permutation representation, supplying both the operators and
the group-algebra action; use `permOp_tprod` and `toMatrix_permOp_apply` for
computation. Cycle counts use `σ.partition.parts.card`, including fixed points.

The moment API is `SchurWeyl.momentOp k μ : MatrixMap …` in `LeanHaar.Moment`,
with `[IsProbabilityMeasure μ]`; its Haar specialization is `momentOp k (haarProb d)`. To average an endomorphism `O`
of the tensor space, apply `momentOp k μ` to its matrix `LinearMap.toMatrix b b O`,
where `b` is the standard tensor-product basis.

The circuit API defines `localGate` and `ringPairs`; the layer formula binds its permutation matrices locally.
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

The declaration check verifies the recorded blueprint declaration names. PDF and web builds
are separate: with Lean Blueprint and its TeX tools installed, run
`leanblueprint pdf` and `leanblueprint web` from the repository root.
