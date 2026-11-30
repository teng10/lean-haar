/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic

/-!
# Contracting a tensor against an operator

`partialTraceFirst ρ` sends `X ⊗ Y` to `Tr(ρ X) • Y`. The remaining factor can
belong to any module, including another tensor product. Repeating this operation
contracts successive operator factors; no separate contraction for each tensor
order is needed.

Observation 58 applies it once to the second moment. For the third moment `T`,
contract against `ρ`, then against `B`, and take the trace pairing with `B`:
`Tr(B ∘ partialTraceFirst B (partialTraceFirst ρ T))`.

These are formal tensors of endomorphisms, not endomorphisms of a tensor-product
state space. No identification between those spaces is assumed here.
-/

noncomputable section

namespace LinearMap

open scoped TensorProduct

variable {𝕜 V W : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup W] [Module 𝕜 W]

/-- Contract the first operator factor against `ρ`, leaving the remaining factor:
`X ⊗ Y ↦ Tr(ρ X) • Y`. -/
def partialTraceFirst (ρ : Module.End 𝕜 V) :
    Module.End 𝕜 V ⊗[𝕜] W →ₗ[𝕜] W :=
  TensorProduct.lift
    ((LinearMap.lsmul 𝕜 W).comp ((LinearMap.trace 𝕜 V).comp (LinearMap.mulLeft 𝕜 ρ)))

@[simp] theorem partialTraceFirst_tmul (ρ X : Module.End 𝕜 V) (Y : W) :
    partialTraceFirst ρ (X ⊗ₜ[𝕜] Y) = LinearMap.trace 𝕜 V (ρ ∘ₗ X) • Y := rfl

end LinearMap
