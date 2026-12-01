/-
Copyright (c) 2025-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

import LeanHaar.TensorPower.Matrix

/-!
# Vectorization of tensor-power operators

`SchurWeyl.endVec` sends an operator on `(ℂ^d)^{⊗k}` to the vector of its matrix entries in
the computational basis, in row-column order. It is a linear equivalence onto a Euclidean
space, and the inner product of two vectorized operators is their Hilbert–Schmidt inner
product `Tr(A† B)`.

Mathlib's `Matrix.vec` reads entries in column-major order and lands in a plain function
type, so it is not used here.

## Main definitions

* `SchurWeyl.endVec`: vectorization as a linear equivalence.

## Main statements

* `SchurWeyl.endVec_apply`: the entry at `(I, J)` is the matrix entry in row `I`, column `J`.
* `SchurWeyl.inner_endVec_endVec`: `⟪endVec X, endVec Y⟫ = Tr(X† Y)`.
-/

noncomputable section

open scoped InnerProductSpace Matrix

namespace SchurWeyl

variable {d k : ℕ}

/-- The Hilbert–Schmidt vectorization of an operator on `(ℂ^d)^{⊗k}`: the vector of its matrix
entries in the computational basis, as a linear equivalence onto a Euclidean space. The
standard inner product of two such vectors is the Hilbert–Schmidt inner product `Tr(A† B)`
(`inner_endVec_endVec`). -/
def endVec : Module.End ℂ (TensV d k) ≃ₗ[ℂ]
    EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) :=
  LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) ≪≫ₗ (Matrix.ofLinearEquiv ℂ).symm ≪≫ₗ
    (LinearEquiv.curry ℂ ℂ _ _).symm ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

/-- Vectorization reads the operator's matrix in row-column order. -/
lemma endVec_apply (O : Module.End ℂ (TensV d k))
    (p : (Fin k → Fin d) × (Fin k → Fin d)) :
    endVec O p = LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) O p.1 p.2 := rfl

/-- The vectorized inner product is the Hilbert–Schmidt inner product,
`⟨⟨A|B⟩⟩ = Tr(A† B)`, where `A†` is the conjugate transpose of the matrix of `A` in the
computational basis. -/
lemma inner_endVec_endVec (X Y : Module.End ℂ (TensV d k)) :
    (inner ℂ (endVec X) (endVec Y) : ℂ)
      = ((LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X)ᴴ * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) Y).trace := by
  set A := LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X with hA
  set B := LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) Y with hB
  -- The inner product of the two lists of matrix entries, ...
  have hlhs : (inner ℂ (endVec X) (endVec Y) : ℂ)
      = ∑ i, ∑ j, (starRingEnd ℂ) (A i j) * B i j := by
    simp only [endVec_apply, hA, hB, PiLp.inner_apply, RCLike.inner_apply,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- ... and the trace of `A† B`, are the same double sum.
  have hrhs : (Aᴴ * B).trace = ∑ i, ∑ j, (starRingEnd ℂ) (A j i) * B j i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diag, Matrix.conjTranspose_apply]
  rw [hlhs, hrhs, Finset.sum_comm]

end SchurWeyl

end
