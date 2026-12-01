/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import LeanHaar.ForPhyslib.PiProd
import LeanHaar.TensorPower.Matrix
import LeanHaar.Commutation

/-!
# Tensor-power operators in Physlib's matrix coordinates

These identities connect the abstract tensor-power actions to `Matrix.piProd`
and Mathlib's permutation matrices. Rows are output configurations and columns
are input configurations. The tensor basis is used only to state this connection;
the matrix formulas use the same configuration index `Fin k → Fin d`.
-/

noncomputable section

namespace SchurWeyl

variable {d k : ℕ}

/-- The computational-basis matrix of `M^{⊗k}` is `Matrix.piProd` of the constant family
at `M`; its `(I, J)` entry is `∏ c, M (I c) (J c)`. -/
theorem toMatrix_diagAction_toLin' (k : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)
      (diagAction d k (Matrix.toLin' M)) = Matrix.piProd fun _ : Fin k => M := by
  ext I J
  rw [toMatrix_diagAction]
  simp only [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
    Matrix.piProd, Matrix.of_apply]

/-- `permOp d σ` sends the tensor-basis vector indexed by `J` to that indexed by
`J ∘ σ⁻¹`. Its matrix has entry `1` exactly when the output index `I` equals `J ∘ σ⁻¹`. -/
theorem toMatrix_permOp (σ : Equiv.Perm (Fin k)) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (permOp d σ) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) := by
  ext I J
  have h : (σ.arrowCongr (Equiv.refl (Fin d)))⁻¹ I = J ↔ I = J ∘ σ.symm := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    rfl
  rw [permOp, toMatrix_permAction]
  simp only [Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, h]

/-- Permuting tensor copies commutes with applying the same matrix on every copy. -/
theorem permMatrix_commute_piProd (σ : Equiv.Perm (Fin k))
    (M : Matrix (Fin d) (Fin d) ℂ) :
    Commute (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))))
      (Matrix.piProd fun _ : Fin k => M) := by
  rw [← toMatrix_permOp, ← toMatrix_diagAction_toLin']
  change LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (permOp d σ) *
      LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)
        (diagAction d k (Matrix.toLin' M)) = _
  rw [← LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k),
    ← LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)]
  exact congrArg _ (permAction_diagAction_comm σ (Matrix.toLin' M))

end SchurWeyl
