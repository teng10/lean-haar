/-
Copyright (c) 2025-2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Hilbert–Schmidt vectorization of matrices

`SchurWeyl.matrixVec` sends a matrix to the vector of its entries in row-column order.
It is a linear equivalence onto a Euclidean space, and the inner product of two
vectorized matrices is their Hilbert–Schmidt pairing `Tr(X† Y)`. The row and column
index types may differ; no tensor-power representation or choice of basis is needed.

Mathlib's `Matrix.vec` reads entries in column-major order and lands in a plain function
type. Here the row-column coordinates agree with the standard matrix basis, while
`EuclideanSpace` supplies the inner product.
-/

noncomputable section

open scoped InnerProductSpace Matrix

namespace SchurWeyl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Hilbert–Schmidt vectorization: `X ↦ |X⟩⟩`, with coordinate `(i,j)` equal to `X i j`.
Its inner product is `Tr(X† Y)`, without dimension-dependent normalization. -/
def matrixVec : Matrix m n ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (m × n) :=
  (Matrix.stdBasis ℂ m n).equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

/-- Vectorization reads matrix entries in row-column order. -/
lemma matrixVec_apply (X : Matrix m n ℂ) (p : m × n) : matrixVec X p = X p.1 p.2 := rfl

/-- The vectorized inner product is the Hilbert–Schmidt pairing `⟨⟨X|Y⟩⟩ = Tr(X† Y)`. -/
lemma inner_matrixVec_matrixVec (X Y : Matrix m n ℂ) :
    (inner ℂ (matrixVec X) (matrixVec Y) : ℂ) = (Xᴴ * Y).trace := by
  have hlhs : (inner ℂ (matrixVec X) (matrixVec Y) : ℂ) =
      ∑ i, ∑ j, (starRingEnd ℂ) (X i j) * Y i j := by
    simp only [PiLp.inner_apply, matrixVec_apply, RCLike.inner_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hrhs : (Xᴴ * Y).trace = ∑ i, ∑ j, (starRingEnd ℂ) (X j i) * Y j i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diag, Matrix.conjTranspose_apply]
  rw [hlhs, hrhs, Finset.sum_comm]

end SchurWeyl
