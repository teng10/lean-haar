/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Tensor powers and their permutation and diagonal actions

On Mathlib’s tensor power `TensorPower ℂ k (Fin d → ℂ)`, this file defines the
permutation representation `permOp` and the diagonal action `diagAction`, with
their elementary computation rules. Downstream files write this space as
`⨂[ℂ]^k (Fin d → ℂ)`, Mathlib’s scoped notation from `open scoped TensorProduct`.

The diagonal action is defined on all endomorphisms, as used by the polynomial proof.
Use the generic `map_one` and `map_pow` lemmas for identity and power preservation.
Commutation of the two actions is proved in `LeanHaar.Commutation`.
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

/-! ### Permutation action -/

/-- The permutation representation `σ ↦ W_σ` of `S_k` on `V^{⊗k}`.
For `σ : Equiv.Perm (Fin k)`, the operator permutes the tensor factors:
`W_σ (v₁ ⊗ ⋯ ⊗ vₖ) = v_{σ⁻¹(1)} ⊗ ⋯ ⊗ v_{σ⁻¹(k)}`. Here `V = ℂᵈ`. -/
def permOp (d : ℕ) {k : ℕ} :
    Representation ℂ (Equiv.Perm (Fin k)) (TensorPower ℂ k (Fin d → ℂ)) where
  toFun σ := (PiTensorProduct.reindex ℂ (fun _ : Fin k => Fin d → ℂ) σ).toLinearMap
  map_one' := congrArg (fun e : ⨂[ℂ]^k (Fin d → ℂ) ≃ₗ[ℂ] ⨂[ℂ]^k (Fin d → ℂ) => e.toLinearMap)
    PiTensorProduct.reindex_refl
  map_mul' σ τ := congrArg LinearEquiv.toLinearMap (PiTensorProduct.reindex_trans τ σ).symm

/-- The permutation operators form a representation: `V_d(σ π) = V_d(σ) V_d(π)`. -/
theorem permOp_mul (d : ℕ) {k : ℕ} (σ π : Equiv.Perm (Fin k)) :
    permOp d (σ * π) = permOp d σ ∘ₗ permOp d π :=
  map_mul (permOp d) σ π

variable {d k : ℕ}

/-- Behavior of `permOp` on elementary tensors. -/
theorem permOp_tprod (σ : Equiv.Perm (Fin k)) (v : Fin k → (Fin d → ℂ)) :
    permOp d σ (PiTensorProduct.tprod ℂ v) =
    PiTensorProduct.tprod ℂ (fun i => v (σ.symm i)) :=
  PiTensorProduct.reindex_tprod (R := ℂ) σ v

/-! ### Diagonal action -/

/-- The diagonal action `g^{⊗k}` on the tensor power `V^{⊗k}`, as a monoid homomorphism of the
multiplicative monoid `End(V)`. Given `g : End(V)`, it acts as `g` on each tensor factor:
`g^{⊗k} (v₁ ⊗ ⋯ ⊗ vₖ) = g(v₁) ⊗ ⋯ ⊗ g(vₖ)`. Here `V = ℂᵈ`. -/
noncomputable def diagAction (d k : ℕ) :
    Module.End ℂ (Fin d → ℂ) →* Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)) :=
  PiTensorProduct.mapMonoidHom.comp (Pi.constMonoidHom (Fin k) _)

/-- Behavior of `diagAction` on elementary tensors. -/
theorem diagAction_tprod (g : Module.End ℂ (Fin d → ℂ)) (v : Fin k → (Fin d → ℂ)) :
    diagAction d k g (PiTensorProduct.tprod ℂ v) =
    PiTensorProduct.tprod ℂ (fun i => g (v i)) :=
  PiTensorProduct.map_tprod _ v

/-- The diagonal action is multiplicative: `g^{⊗k} ∘ h^{⊗k} = (g ∘ h)^{⊗k}`. -/
theorem diagAction_comp (g h : Module.End ℂ (Fin d → ℂ)) :
    diagAction d k g ∘ₗ diagAction d k h = diagAction d k (g ∘ₗ h) :=
  (map_mul (diagAction d k) g h).symm

/-- The diagonal action is homogeneous of degree `k`: `(c • g)^{⊗k} = c ^ k • g^{⊗k}`.
It is not linear in `g` in general; for `k = 1` it is linear. -/
@[simp]
theorem diagAction_smul (c : ℂ) (g : Module.End ℂ (Fin d → ℂ)) :
    diagAction d k (c • g) = c ^ k • diagAction d k g := by
  ext x
  simp [diagAction_tprod, MultilinearMap.map_smul_univ (f := PiTensorProduct.tprod ℂ)]

end SchurWeyl

end
