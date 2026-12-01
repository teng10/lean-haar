/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Multilinear.Pi
import Mathlib.Tactic
import LeanHaar.TensorPower

/-!
# Commutation of permutation and diagonal actions

This file proves that the permutation action `W_σ` commutes with the diagonal action `g^{⊗k}`.
This is a fundamental fact underlying Schur-Weyl duality: the images of the symmetric group
and the general linear group in `End(V^{⊗k})` mutually commute.

## Main results

* `SchurWeyl.permAction_diagAction_comm` - `W_σ ∘ g^{⊗k} = g^{⊗k} ∘ W_σ`
* `SchurWeyl.permImage_subset_centralizer_diagImage` - permutation operators commute with
  all diagonal operators
* `SchurWeyl.diagImage_subset_centralizer_permImage` - diagonal operators commute with
  all permutation operators
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-- The permutation action commutes with the diagonal action on elementary tensors. -/
theorem permAction_diagAction_tprod (σ : Equiv.Perm (Fin k))
    (g : Module.End ℂ (Fin d → ℂ)) (v : Fin k → (Fin d → ℂ)) :
    (permAction d k σ) (diagAction d k g (PiTensorProduct.tprod ℂ v)) =
    diagAction d k g ((permAction d k σ) (PiTensorProduct.tprod ℂ v)) := by
  simp [permAction_tprod, diagAction_tprod]

/-
The permutation action commutes with the diagonal action:
`W_σ ∘ g^{⊗k} = g^{⊗k} ∘ W_σ` as linear maps on `V^{⊗k}`.
-/
theorem permAction_diagAction_comm (σ : Equiv.Perm (Fin k))
    (g : Module.End ℂ (Fin d → ℂ)) :
    (permAction d k σ).toLinearMap ∘ₗ diagAction d k g =
    diagAction d k g ∘ₗ (permAction d k σ).toLinearMap := by
  ext x
  simpa using permAction_diagAction_tprod σ g (fun i => Pi.single (x i) 1)

/-- Every permutation operator lies in the centralizer of the diagonal image. -/
theorem permImage_subset_centralizer_diagImage :
    Set.range (permOp (k := k) d) ⊆ (Set.range (diagAction d k)).centralizer := by
  intro x hx
  obtain ⟨σ, rfl⟩ := hx
  intro y hy
  obtain ⟨g, rfl⟩ := hy
  exact (permAction_diagAction_comm σ g).symm

/-- Every diagonal operator lies in the centralizer of the permutation image. -/
theorem diagImage_subset_centralizer_permImage :
    Set.range (diagAction d k) ⊆ (Set.range (permOp (k := k) d)).centralizer := by
  intro x hx
  obtain ⟨g, rfl⟩ := hx
  intro y hy
  obtain ⟨σ, rfl⟩ := hy
  exact permAction_diagAction_comm σ g

end SchurWeyl

end
