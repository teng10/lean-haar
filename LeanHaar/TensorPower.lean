/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tensor powers and their permutation and diagonal actions

This file constructs the tensor power `(ℂ^d)^{⊗k}`, the permutation action `permAction`,
and the diagonal action `diagAction`, with their elementary computation rules.

The diagonal action is defined on all endomorphisms, as used by the polynomial proof.
Use the generic `map_one` and `map_pow` lemmas for identity and power preservation.
Commutation of the two actions is proved in `LeanHaar.Commutation`.
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

/-- The `k`-fold tensor power of `ℂ^d`, defined as `⨂[ℂ] (i : Fin k), (Fin d → ℂ)`. -/
abbrev TensV (d k : ℕ) : Type :=
  PiTensorProduct ℂ (fun (_ : Fin k) => (Fin d → ℂ))

/-! ### Permutation action -/

/-- The permutation operator `W_σ` on the tensor power `V^{⊗k}`.
Given `σ : Equiv.Perm (Fin k)`, this acts by permuting the tensor factors:
`W_σ (v₁ ⊗ ⋯ ⊗ vₖ) = v_{σ⁻¹(1)} ⊗ ⋯ ⊗ v_{σ⁻¹(k)}`. -/
noncomputable def permAction (d k : ℕ) :
    Equiv.Perm (Fin k) →* (TensV d k ≃ₗ[ℂ] TensV d k) where
    toFun σ := PiTensorProduct.reindex ℂ _ σ
    map_one' := PiTensorProduct.reindex_refl
    map_mul' σ τ := (PiTensorProduct.reindex_trans τ σ).symm

/-- The underlying endomorphism of the tensor-factor permutation action. -/
def permOp (d : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : Module.End ℂ (TensV d k) :=
  (permAction d k σ).toLinearMap

/-- The permutation operator attached to the identity permutation is the identity map. -/
theorem permOp_one (d k : ℕ) : permOp d (1 : Equiv.Perm (Fin k)) = LinearMap.id := by
  exact congrArg (fun e : TensV d k ≃ₗ[ℂ] TensV d k => e.toLinearMap)
    (map_one (permAction d k))

/-- The permutation operators form a representation: `V_d(σ π) = V_d(σ) V_d(π)`. -/
theorem permOp_mul (d : ℕ) {k : ℕ} (σ π : Equiv.Perm (Fin k)) :
    permOp d (σ * π) = permOp d σ ∘ₗ permOp d π := by
  exact congrArg (fun e : TensV d k ≃ₗ[ℂ] TensV d k => e.toLinearMap)
    (map_mul (permAction d k) σ π)

variable {d k : ℕ}

/-- Behavior of `permAction` on elementary tensors. -/
theorem permAction_tprod (σ : Equiv.Perm (Fin k)) (v : Fin k → (Fin d → ℂ)) :
    permAction d k σ (PiTensorProduct.tprod ℂ v) =
    PiTensorProduct.tprod ℂ (fun i => v (σ.symm i)) :=
  PiTensorProduct.reindex_tprod σ v

/-! ### Diagonal action -/

/-- The diagonal action `g^{⊗k}` on the tensor power `V^{⊗k}`, as a monoid homomorphism of the
multiplicative monoid `End(V)`. Given `g : End(V)`, it acts as `g` on each tensor factor:
`g^{⊗k} (v₁ ⊗ ⋯ ⊗ vₖ) = g(v₁) ⊗ ⋯ ⊗ g(vₖ)`. -/
noncomputable def diagAction (d k : ℕ) : Module.End ℂ (Fin d → ℂ) →* Module.End ℂ (TensV d k) :=
  PiTensorProduct.mapMonoidHom.comp (Pi.constMonoidHom (Fin k) _)

/-- `diagAction g` is `PiTensorProduct.map` of the constant family at `g`. Deliberately not a
`simp` lemma: unfolding the bundled homomorphism hides the `diagAction`-level rewrites. -/
theorem diagAction_apply (g : Module.End ℂ (Fin d → ℂ)) :
    diagAction d k g = PiTensorProduct.map (fun _ : Fin k ↦ g) := rfl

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
