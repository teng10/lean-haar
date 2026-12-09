# Circuit interface

The circuit library provides gate placement and open or periodic brickwork geometry. Its averages use the core
`momentOp` for probability measures, whose type is Physlib's `MatrixMap`: a complex-linear map from
matrices to matrices.

| Construction | Meaning |
| --- | --- |
| `localGate q sites U` | Act by `U` on an ordered block of sites and by identity elsewhere. |
| `ringPairs m t` | Ordered disjoint pairs in layer `t` on a ring of `2*m` sites; alternate the unshifted and one-site-shifted matchings. |
| `openLayer m t` | A list of ordered site pairs: `m` adjacent pairs in even layers, `m-1` in odd layers, without the wrap. |

Import `LeanHaar.Circuits.Circuit` for placement and averaging, or
`LeanHaar.Circuits.Layer` for disjoint-layer laws, boundary geometry and Weingarten evaluation.

Both geometries concern sites only, independently of the gate distribution and
copy count. `openLayer_eq_take` identifies the open gate list with the
appropriate prefix of the periodic list. For four sites, the first layer is
`(0,1),(2,3)` in either geometry; the next is `(1,2),(3,0)` on the ring and
`(1,2)` on the open chain. The open layer stores pairs of bounded site indices;
`localGate` accepts site embeddings, so constructing gates from this list requires
converting each pair to an embedding with distinct endpoints. Channels use local
products of `momentOp` below.

`localGate` places a physical gate before taking tensor powers: it tensors the
local gate by identity and reorders coordinates to match the chosen sites.
`Matrix.piProd` then repeats that whole-register matrix across copies.
The construction uses Mathlib's `Unitary.map` for the unitary-group laws.

## Schedules and sampling

A schedule is `sites : Fin length → (Fin s ↪ Fin n)`: `length` gate occurrences,
each acting on `s` ordered sites of an `n`-site register of local dimension `q`.
Occurrences may overlap, repeat, or leave sites untouched. Each occurrence has an
independent sample from `haarProb (q ^ s)`, even when placements repeat.
Statements bind the averaged channel of one placed gate as `Φ` and take the
product in schedule order:

```lean
let Φ := fun block : Fin s ↪ Fin n =>
  momentOp k ((haarProb (q ^ s)).map (localGate q block))
(List.ofFn fun i => Φ (sites i)).prod
```

The physical unitary is

```lean
(List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod
```

Thus gates listed as A then B act as `B * A`. If `V = U⊗k`, their observable
channel sends `O` to `V† O V`. Channel composition is in schedule order:
`M_A * M_B`, acting as `M_A (M_B O)`. The empty circuit is the identity channel.

`momentOp_circuit` proves that the product of local averages equals the
moment of the independent-sample ensemble. `prod_momentOp_apply` gives its
matrix integral on **every** input, including inputs that do not factor over
gates. `prod_momentOp_apply_entry` gives the individual entries. None of these
results assumes disjointness or a bound on the copy number.

When restating the matrix-valued integral in `prod_momentOp_apply`, use
`open scoped Matrix.Norms.L2Operator` to match the theorem. The channel itself,
scalar entry formula, and CP/Choi operations need no matrix-norm scope.

```lean
import LeanHaar.Circuits.Layer

open MeasureTheory SchurWeyl SchurWeyl.Circuits

example {s n l₁ l₂ : ℕ} (q k : ℕ)
    (first : Fin l₁ → (Fin s ↪ Fin n))
    (second : Fin l₂ → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n =>
      momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i => Φ (Fin.append first second i)).prod =
      (List.ofFn fun i => Φ (first i)).prod * (List.ofFn fun i => Φ (second i)).prod :=
  prod_momentOp_append q k first second
```

## Channel properties and matrix views

Every circuit channel is completely positive, unital and trace preserving.
The global Haar reference is `momentOp k (haarProb (q ^ n))`.
Use `← momentOp_circuit` to express the product as one `momentOp`; then
`momentOp_isCompletelyPositive`, `momentOp_one`, `momentOp_isTracePreserving`,
`momentOp_mul_haar` and `momentOp_haar_mul` supply its general channel properties
and both Haar absorption identities. Approximation statements can use Physlib
directly, for example

```lean
MatrixMap.IsCompletelyPositive (C - ((1 - ε : ℝ) : ℂ) • H)
```

Here `C` and `H` are circuit and Haar channels on the same matrix space.
The interface makes this statement expressible; it does not prove such a bound.
This is a Heisenberg comparison. For the same physical ensemble, the Schrödinger
channel is `C.dual`, which `dual_prod_momentOp` identifies with the product
on the reversed schedule. Trace duality preserves complete positivity and fixes `H`,
so the two comparisons are equivalent.

For a channel `M`, Physlib supplies two different matrix views:

- `MatrixMap.toMatrix M` is its transfer matrix: `T(M) vec(O) = vec(M O)`.
- `M.choi_matrix` has entries `J(M)_(i,a),(j,b) = M(E_ab)_(i,j)`.
  The indices are output–input pairs; no dimension normalization is included.

Our matrix vectorization is `matrixVec O (i,j) = O i j`. The theorems in `LeanHaar.Moment`
`transfer_matrixVec` and `choi_conj_matrixVec` prove the transfer identity and
`J(O ↦ K O K†) = vec(K) vec(K)†`. Transfer and Choi matrices arrange the same
channel coefficients differently; they are not the same matrix.

Physlib's `M.dual` uses the bilinear pairing `Tr(A B)`. The Hilbert–Schmidt
inner product is `Tr(A† B)`, so its adjoint sends `B` to `(M.dual B†)†`
(`adjoint_transfer_matrixVec`). For circuits, `dual_prod_momentOp` identifies
the trace dual with the reversed schedule, using Haar inversion invariance.

## Covering layers

Disjoint placements commute. Their channel is trace-self-dual and idempotent,
even when only part of the register is covered or `k` exceeds the local dimension.
These conclusions are not asserted for arbitrary overlapping schedules.

A covering layer uses one equivalence

```lean
e : Fin m × Fin s ≃ Fin n
```

Here `e (g,a)` is local site `a` of gate `g`, and `(e.symm i).1` owns site `i`.
For `hk : k ≤ q ^ s`, `prod_momentOp_eq_weingarten_sum q hk e O` states that the
layer's channel `C`, the product of `Φ (sites g)` with `sites g` the embedding
`a ↦ e (g, a)`, satisfies

$$
C(O)=\sum_{\sigma,\pi}
\left(\prod_g G^{-1}_{\sigma_g,\pi_g}\right)
\operatorname{Tr}(P_\pi^\dagger O)\,P_\sigma,
$$

Here `G` is Mathlib’s Gram matrix of the vectorized copy-permutation matrices
for a single `q ^ s`-dimensional gate, written `G[q ^ s, k]` with file-local
notation. The theorem binds `P` locally as the tensor product of the gate
permutation matrices, read in register coordinates:

$$
P_\sigma(I,J)=\prod_g P_{\sigma_g}(I|_g,J|_g).
$$

`restrict I g` reads the replicated configuration on gate `g`. In Lean,
`P σ` uses `Matrix.piProd` and `.submatrix restrict restrict`.
This holds for arbitrary `O`. Only this expansion needs the dimension bound
and a full covering; the general circuit and disjoint-layer laws do not.

Register coordinates use Mathlib's `finFunctionFinEquiv`: site zero is the least
significant digit. The order inside an embedding matters; a wrapping gate on
`(3,0)` reads site 3 first.

## Four-qubit application and checks

[FourQubit](../LeanHaar/Applications/MagicMonotone/FourQubit.lean) evaluates
two layers of fourth moments for four qubits. The matchings `ringPairs 2 0` and
`ringPairs 2 1` are `(0,1)(2,3)` and `(1,2)(3,0)`. The channel is bound locally as
the product of their gate moments. The literal four-gate `Fin.append` schedule,
`momentOp_circuit` and `prod_momentOp_append` identify it with independent Haar
sampling; the covering-layer formula evaluates each layer.

The expected stabilizer purity of `|0000⟩` is **27401/120050**.
[Application tests](../test/LeanHaarTest/MagicMonotone.lean) check state purity,
the literal ordered-gate channel and the exact-value theorem's physical schedule.
The [general circuit tests](../test/LeanHaarTest/Circuits.lean) check chronology,
placement, independent samples, arbitrary matrix inputs, partial layers and the
covering formula. Neither application result asserts a circuit-design error bound.

`Moment` owns the channel, its Haar laws for continuous unitary homomorphisms,
and the matrix-view identities above. The three circuit modules specialize this API
to local gates, schedules and layers. This follows
the [cleanup guide](../ApplicationCleanupGuide.md#reconsider-the-proof-before-preserving-its-definitions):
choose the mathematical argument first, then retain only the constructions it needs.
