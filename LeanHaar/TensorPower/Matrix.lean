/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

import LeanHaar.TensorPower

/-!
# Matrix coordinates for tensor-power operators

The standard tensor basis `tensorBasis` is indexed by functions `Fin k → Fin d`.
Mathlib’s `LinearMap.toMatrix` identifies endomorphisms of the tensor power
with matrices in this basis; `Matrix.toLin` gives the inverse. Rows index output
coefficients and columns index input basis vectors.

Mathlib supplies the identity, multiplication and composition laws.
The computation rules describe permutation operators, tensor powers of arbitrary
endomorphisms, and tensor powers of diagonal endomorphisms. This coordinate API is
shared by the centralizer proofs, Haar integration, and Weingarten vectorization.
It does not depend on Schur–Weyl duality or the double-centralizer theorem.
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-- The standard tensor basis, indexed by `I : Fin k → Fin d`. Its vector at `I` is
the elementary tensor whose factor at `m` is the standard basis vector at `I m`. -/
def tensorBasis (d k : ℕ) :
    Module.Basis ((i : Fin k) → Fin d) ℂ (TensorPower ℂ k (Fin d → ℂ)) :=
  Basis.piTensorProduct (fun (_ : Fin k) => Pi.basisFun ℂ (Fin d))

/-- `W_σ(e_I) = e_{I ∘ σ⁻¹}`. -/
theorem permOp_tensorBasis (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin d) :
    (permOp d σ) (tensorBasis d k I) = tensorBasis d k (I ∘ σ.symm) := by
  simp only [tensorBasis, Basis.piTensorProduct_apply, permOp_tprod, Function.comp_apply]

/-- Matrix of `W_σ`. -/
theorem toMatrix_permOp_apply (σ : Equiv.Perm (Fin k)) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (permOp d σ) I J =
    if I = J ∘ σ.symm then 1 else 0 := by
  simp [LinearMap.toMatrix_apply, permOp_tensorBasis, Finsupp.single_apply, eq_comm]

/-- `permOp d σ` sends the tensor-basis vector indexed by `J` to that indexed by
`J ∘ σ⁻¹`. Its matrix has entry `1` exactly when the output index `I` equals `J ∘ σ⁻¹`. -/
theorem toMatrix_permOp (σ : Equiv.Perm (Fin k)) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (permOp d σ) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) := by
  ext I J
  have h : (σ.arrowCongr (Equiv.refl (Fin d)))⁻¹ I = J ↔ I = J ∘ σ.symm := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    rfl
  rw [toMatrix_permOp_apply]
  simp only [Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, h]

/-- Matrix of `g^{⊗k}`. -/
theorem toMatrix_diagAction (g : Module.End ℂ (Fin d → ℂ)) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k g) I J =
    ∏ m : Fin k,
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) g (I m) (J m) := by
  rw [LinearMap.toMatrix_apply]
  unfold diagAction tensorBasis
  simp +decide [PiTensorProduct.map_tprod, Basis.piTensorProduct_apply]

/-- For a diagonal `g` with entries `f`, `g^{⊗k}` is diagonal with entries `∏ f(I(m))`. -/
theorem diagAction_diagonal (f : Fin d → ℂ) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (LinearMap.pi (fun i => f i • LinearMap.proj i))) I J =
    if I = J then ∏ m : Fin k, f (I m) else 0 := by
  rw [ toMatrix_diagAction ];
  split_ifs <;> simp_all +decide [ Finset.prod_eq_zero_iff, Pi.single_apply ];
  grind

end SchurWeyl

end
