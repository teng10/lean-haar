/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

import LeanHaar.TensorPower

/-!
# Matrix coordinates for tensor-power operators

The standard tensor basis `tensorBasis` is indexed by functions `Fin k → Fin d`.
The linear equivalence `toEndMatrix` identifies endomorphisms of the tensor power
with matrices in this basis, with rows indexing output coefficients and columns
indexing input basis vectors.

The basic conversion laws preserve identity, multiplication and composition.
The computation rules describe permutation operators, tensor powers of arbitrary
endomorphisms, and tensor powers of diagonal endomorphisms. This coordinate API is
shared by the centralizer proofs, Haar integration, and Weingarten vectorization.
It does not depend on Schur–Weyl duality or the double-centralizer theorem.

The file also provides the dimension of the tensor power as the trace of its identity
(`trace_id_tensV`), and the tensor products of matrices `tensorOp` and `tensorPow` with
their matrix entries and composition law.
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-- The standard tensor basis, indexed by `I : Fin k → Fin d`. Its vector at `I` is
the elementary tensor whose factor at `m` is the standard basis vector at `I m`. -/
def tensorBasis (d k : ℕ) :
    Module.Basis ((i : Fin k) → Fin d) ℂ (TensV d k) :=
  Basis.piTensorProduct (fun (_ : Fin k) => Pi.basisFun ℂ (Fin d))

/-- The tensor power is finite-dimensional, witnessed by its standard tensor basis. -/
instance tensV_module_finite (d k : ℕ) : Module.Finite ℂ (TensV d k) :=
  Module.Finite.of_basis (tensorBasis d k)

/-- The trace of the identity of `(ℂ^d)^{⊗k}` is the dimension `d^k` of that space. -/
theorem trace_id_tensV (d k : ℕ) :
    LinearMap.trace ℂ (TensV d k) LinearMap.id = (d : ℂ) ^ k := by
  rw [LinearMap.trace_id, Module.finrank_eq_card_basis (tensorBasis d k)]
  simp

/-- Matrix coordinates in `tensorBasis`. Entry `(I, J)` is the coefficient of the
basis vector at `I` in the image of the basis vector at `J`. The inverse converts
a matrix back to an endomorphism with these coordinates. -/
def toEndMatrix (d k : ℕ) :
    Module.End ℂ (TensV d k) ≃ₗ[ℂ]
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)

/-- The matrix of the identity operator is the identity matrix. -/
lemma toEndMatrix_one {d k : ℕ} : toEndMatrix d k 1 = 1 :=
  LinearMap.toMatrix_one (tensorBasis d k)

/-- The matrix of a composition of operators is the product of their matrices. -/
lemma toEndMatrix_mul {d k : ℕ} (X Y : Module.End ℂ (TensV d k)) :
    toEndMatrix d k (X * Y) = toEndMatrix d k X * toEndMatrix d k Y :=
  LinearMap.toMatrix_mul (tensorBasis d k) X Y

/-
Matrix of a composition: `toEndMatrix (f ∘ₗ g) = toEndMatrix f * toEndMatrix g`.
-/
theorem toEndMatrix_comp (f g : Module.End ℂ (TensV d k)) :
    toEndMatrix d k (f ∘ₗ g) = toEndMatrix d k f * toEndMatrix d k g :=
  LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k) f g

/-- `W_σ(e_I) = e_{I ∘ σ⁻¹}`. -/
theorem permAction_tensorBasis (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin d) :
    (permAction d k σ) (tensorBasis d k I) = tensorBasis d k (I ∘ σ.symm) := by
  unfold permAction; simp +decide [tensorBasis]

/-- Matrix of `W_σ`. -/
theorem toEndMatrix_permAction (σ : Equiv.Perm (Fin k)) (I J : Fin k → Fin d) :
    toEndMatrix d k ((permAction d k σ).toLinearMap) I J =
    if I = J ∘ σ.symm then 1 else 0 := by
  convert LinearMap.toMatrix_apply (tensorBasis d k) (tensorBasis d k)
    ((permAction d k σ).toLinearMap) I J using 1
  erw [permAction_tensorBasis]
  aesop

/-- Matrix of `g^{⊗k}`. -/
theorem toEndMatrix_diagAction (g : Module.End ℂ (Fin d → ℂ)) (I J : Fin k → Fin d) :
    toEndMatrix d k (diagAction d k g) I J =
    ∏ m : Fin k,
      LinearMap.toMatrix (Pi.basisFun ℂ (Fin d)) (Pi.basisFun ℂ (Fin d)) g (I m) (J m) := by
  unfold toEndMatrix
  rw [LinearMap.toMatrix_apply]
  unfold diagAction tensorBasis
  simp +decide [PiTensorProduct.map_tprod, Basis.piTensorProduct_apply]

/-- For a diagonal `g` with entries `f`, `g^{⊗k}` is diagonal with entries `∏ f(I(m))`. -/
theorem diagAction_diagonal (f : Fin d → ℂ) (I J : Fin k → Fin d) :
    toEndMatrix d k (diagAction d k (LinearMap.pi (fun i => f i • LinearMap.proj i))) I J =
    if I = J then ∏ m : Fin k, f (I m) else 0 := by
  rw [ toEndMatrix_diagAction ];
  split_ifs <;> simp_all +decide [ Finset.prod_eq_zero_iff, Pi.single_apply ];
  grind

/-! ### Tensor products of matrices -/

/-- The operator `f 0 ⊗ f 1 ⊗ ⋯ ⊗ f (k-1)` on the `k`-fold tensor power of `ℂ^d`. -/
def tensorOp (f : Fin k → Matrix (Fin d) (Fin d) ℂ) : Module.End ℂ (TensV d k) :=
  PiTensorProduct.map (fun m => Matrix.toLin' (f m))

/-- The `k`-fold tensor power `M^{⊗k}` of a single matrix. -/
def tensorPow (d k : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : Module.End ℂ (TensV d k) :=
  tensorOp (fun _ : Fin k => M)

/-- The matrix entries of `f 0 ⊗ ⋯ ⊗ f (k-1)` are products of matrix entries. -/
theorem toEndMatrix_tensorOp (f : Fin k → Matrix (Fin d) (Fin d) ℂ) (I J : Fin k → Fin d) :
    toEndMatrix d k (tensorOp f) I J = ∏ m : Fin k, f m (I m) (J m) := by
  unfold toEndMatrix tensorOp
  rw [LinearMap.toMatrix_apply]
  unfold tensorBasis
  simp [PiTensorProduct.map_tprod, Basis.piTensorProduct_apply, Matrix.toLin'_apply]

/-- Tensor products of matrices multiply factorwise. -/
theorem tensorOp_comp (f g : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    tensorOp f ∘ₗ tensorOp g = tensorOp (fun m => f m * g m) := by
  unfold tensorOp
  rw [← PiTensorProduct.map_comp]
  exact congrArg _ (funext fun m => (Matrix.toLin'_mul (f m) (g m)).symm)

/-- The diagonal action of a matrix is its tensor power. -/
theorem diagAction_eq_tensorPow (M : Matrix (Fin d) (Fin d) ℂ) :
    diagAction d k (Matrix.toLin' M) = tensorPow d k M := rfl

end SchurWeyl

end
