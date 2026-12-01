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

The file also provides the dimension of the tensor power as the trace of its identity
(`trace_id_tensV`) and matrix entries of Mathlib’s `PiTensorProduct.map`.
For a family `fᵢ : End(ℂᵈ)`, this map acts by `⊗ᵢ vᵢ ↦ ⊗ᵢ fᵢ(vᵢ)`;
`diagAction d k g` is its constant-family specialization.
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

/-- The trace of the identity of `(ℂ^d)^{⊗k}` is the dimension `d^k` of that space. -/
theorem trace_id_tensV (d k : ℕ) :
    LinearMap.trace ℂ (TensV d k) LinearMap.id = (d : ℂ) ^ k := by
  rw [LinearMap.trace_id, Module.finrank_eq_card_basis (tensorBasis d k)]
  simp

/-- `W_σ(e_I) = e_{I ∘ σ⁻¹}`. -/
theorem permAction_tensorBasis (σ : Equiv.Perm (Fin k)) (I : Fin k → Fin d) :
    (permAction d k σ) (tensorBasis d k I) = tensorBasis d k (I ∘ σ.symm) := by
  unfold permAction; simp +decide [tensorBasis]

/-- Matrix of `W_σ`. -/
theorem toMatrix_permAction (σ : Equiv.Perm (Fin k)) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) ((permAction d k σ).toLinearMap) I J =
    if I = J ∘ σ.symm then 1 else 0 := by
  simp [LinearMap.toMatrix_apply, permAction_tensorBasis, Finsupp.single_apply, eq_comm]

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

/-! ### Tensor products of endomorphisms -/

/-- On `TensV d k`, `PiTensorProduct.map f` sends `⊗ₘ vₘ` to `⊗ₘ fₘ(vₘ)`.
Its `(I, J)` matrix entry is the product of the individual entries. -/
theorem toMatrix_piTensorProduct_map (f : Fin k → Module.End ℂ (Fin d → ℂ))
    (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (PiTensorProduct.map f) I J =
      ∏ m : Fin k, LinearMap.toMatrix' (f m) (I m) (J m) := by
  rw [LinearMap.toMatrix_apply]
  unfold tensorBasis
  simp [PiTensorProduct.map_tprod, Basis.piTensorProduct_apply, LinearMap.toMatrix'_apply]

end SchurWeyl

end
