# Circuit interface

The circuit library has four constructions. It uses the core Haar measure,
tensor action, vectorization and Weingarten coefficients.

| Construction | Meaning |
| --- | --- |
| `localGate q sites U` | Act by `U` on an ordered block of sites and by identity elsewhere. |
| `vecActOn U` | Heisenberg conjugation `(U†)⊗k X U⊗k`, expressed as a continuous linear operator on vectorized operators. |
| `circuitMoment q k sites` | Average the circuit with independent local Haar gates at the specified occurrences. |
| `sitePerm q σ` | Apply copy permutation `σ j` at site `j`; these operators appear in the layer expansion. |

Import `LeanHaar.Circuits.Circuit` for placement and averaging, or
`LeanHaar.Circuits.Layer` for disjoint-layer laws and Weingarten evaluation.

`localGate` places a physical gate before taking tensor powers: it tensors the
local gate by identity and reorders coordinates to match the chosen sites.
`diagAction` then repeats the resulting whole-register operator across copies.
The construction uses Mathlib's `Unitary.map` for the unitary-group laws.

`sitePerm` is local on the copy coordinates: at physical site `j`, it permutes the
`k` copies by `σ j`. After grouping copies by site, these are the local operators
`permOp q (σ j)`. A uniform choice is the whole-register permutation, as proved by
`sitePerm_const`; different choices give the operators in the layer expansion.

## Schedules and sampling

A schedule is simply `sites : Fin length → (Fin s ↪ Fin n)`: `length` gate
occurrences, each acting on `s` ordered sites of an `n`-site register. Every site
has local dimension `q`. Occurrences can overlap, repeat, or leave sites untouched.

The sampled unitary is the ordinary product

```lean
(List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod
```

The reversal fixes chronology: gates listed as A then B act as `B * A`.
Each `samples i` is drawn independently from `haarProb (q ^ s)`, even when two
occurrences use the same placement. The empty product is the identity.

`circuitMoment` multiplies local Haar integrals in schedule order: A then B
gives `M_A * M_B`, acting on observables as `M_A (M_B X)`.
`integral_vecActOn_circuit` proves that this product equals the average of the
sampled circuit under the product measure. It does not assume commutation.
Appending schedules gives:

```lean
import LeanHaar.Circuits.Layer

open MeasureTheory SchurWeyl SchurWeyl.Circuits

example {s n l₁ l₂ : ℕ} (q k : ℕ)
    (first : Fin l₁ → (Fin s ↪ Fin n))
    (second : Fin l₂ → (Fin s ↪ Fin n)) :
    circuitMoment q k (Fin.append first second) =
      circuitMoment q k first * circuitMoment q k second :=
  circuitMoment_append q k first second
```

## Connection to the core

`vecActOn` is a continuous map into continuous linear operators. Its product law
is `vecActOn (U * V) = vecActOn V * vecActOn U`, proved by `vecActOn_mul`.
On a core operator it is exactly the same Heisenberg action:

```lean
example {d k : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (X : Module.End ℂ (TensV d k)) :
    vecActOn U (endVec X) = endVec (actOn X U) :=
  vecActOn_endVec U X

example {d k : ℕ} (X : Module.End ℂ (TensV d k)) :
    (∫ U, vecActOn U ∂haarProb d) (endVec X) = endVec (momentOp X) :=
  integral_vecActOn_endVec X
```

For a circuit, apply `circuitMoment_endVec q k sites X`. It gives the sampled
integral for **every** `X`, including inputs that do not factor over the gates.
Read matrix entries with `circuitMoment_endVec_apply`. If an ordinary operator-valued
map is needed, use `endVec.symm.conj` on the moment's underlying linear map.

The global reference is the ordinary integral `∫ U, vecActOn U ∂haarProb d`.
It is distinct from the average of local circuit gates. The two absorption theorems
`circuitMoment_mul_integral_vecActOn` and `integral_vecActOn_mul_circuitMoment`
relate them without a separate global-average definition.

## Covering layers

For disjoint placements, gates commute. Their moment is self-adjoint and
idempotent, even if they cover only part of the register or `k` exceeds the local
dimension. These properties do not hold for arbitrary overlapping schedules.

A covering layer is specified by one equivalence

```lean
e : Fin m × Fin s ≃ Fin n
```

Here `e (g, a)` is local site `a` of gate `g`. Gate ownership is `(e.symm i).1`.
`circuitMoment_eq_weingarten_sum q hk e`, with `hk : k ≤ q ^ s`, expands the
layer moment using the inverse local Weingarten Gram matrix and `sitePerm` kets.
The full covering proof uses the configuration entry formula for `localGate`.
No separate partition structure or lookup function is required.

Register coordinates use Mathlib's `finFunctionFinEquiv`; site zero is the least
significant digit. The order within each embedding matters. In particular, a
wrapping two-site gate on `(3,0)` reads site 3 first.

## MagicMonotone

MagicMonotone uses the two four-qubit matchings supplied by `finProdFinEquiv` and
its composition with `finRotate 4`. Its named `layerUnitaryA/B` are explicit
products of two placed gates. The shared layer formula and `k4Moment` identify
their averages with the paper's algebraic sums. Physical A-then-B execution gives
the Heisenberg composition `layerA ∘L layerB`, as proved in
[HaarLayers](../LeanHaar/Applications/MagicMonotone/HaarLayers.lean).

The [library tests](../test/LeanHaarTest/Circuits.lean) check ordering, partial
supports, repeated samples, coordinate entries and the Magic connection.

## Proof structure

The four constructions above are the mathematical interface. Their implementation
uses existing structures to avoid a second layer of bookkeeping definitions:
`localGate` inherits the unitary laws through `Unitary.map`, while the site-permutation
overlap proof reduces to a trace, composes the permutations, and factors the trace
over sites. The coordinate regrouping stays local to the construction and trace proof.
This follows the [cleanup guide](../ApplicationCleanupGuide.md#reconsider-the-proof-before-preserving-its-definitions):
choose the mathematical argument first, then decide which definitions it needs.
