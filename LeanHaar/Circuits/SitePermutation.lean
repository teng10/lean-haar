/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.BigOperators.Fin
import LeanHaar.WeingartenInverse

/-!
# Site-wise copy permutations

`sitePerm q g` permutes the copies of each register site independently, with local
permutation `g j` at site `j`. Its vectorized entries and Hilbert–Schmidt overlaps
factor over sites. These facts hold for arbitrary local dimension, register size
and copy number, without a stable-range assumption.
-/

noncomputable section

open scoped InnerProductSpace Matrix
open SchurWeyl

namespace SchurWeyl.Circuits

variable {q n k : ℕ}

/-- The operator on `k` copies of an `n`-site register that permutes the copies of site `j`
by `g j`. -/
def sitePerm (q : ℕ) (g : Fin n → Equiv.Perm (Fin k)) : Module.End ℂ (TensV (q ^ n) k) :=
  let e : (Fin k → Fin (q ^ n)) ≃ (Fin n → Fin k → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  Matrix.toLin (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k)
    ((Matrix.permMatrixHom (R := ℂ)
      (Equiv.piCongrRight (fun j => (g j).arrowCongr (Equiv.refl (Fin q))))).submatrix e e)

/-- Entries of the vectorized site permutation, in the register's own coordinates. -/
theorem endVec_sitePerm_apply (g : Fin n → Equiv.Perm (Fin k))
    (p : (Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :
    endVec (sitePerm q g) p =
      if ∀ j c,
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (p.1 c) j =
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (p.2 ((g j).symm c)) j
      then 1 else 0 := by
  classical
  simp only [endVec_apply, sitePerm, LinearMap.toMatrix_toLin,
    Matrix.submatrix_apply, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.one_apply, Equiv.Perm.inv_def,
    Equiv.symm_apply_eq]
  congr 1
  simp only [funext_iff]
  rfl

/-- Applying one copy permutation at every site is the global copy permutation. -/
theorem sitePerm_const (σ : Equiv.Perm (Fin k)) :
    sitePerm q (fun _ : Fin n => σ) = permOp (q ^ n) σ := by
  apply endVec.injective
  ext p
  rw [endVec_sitePerm_apply, endVec_apply]
  simp only [permOp, toMatrix_permAction]
  refine if_congr ⟨fun h => funext fun c =>
    (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)).injective
      (funext fun j => h j c),
    fun h j c => by rw [h]; rfl⟩ rfl rfl

/-- The identity permutation at every site acts as the identity. -/
theorem sitePerm_one : sitePerm q (fun _ : Fin n => (1 : Equiv.Perm (Fin k))) = 1 := by
  simpa only [permOp_one, Module.End.one_eq_id] using
    (sitePerm_const (q := q) (n := n) (1 : Equiv.Perm (Fin k)))

/-- Composing site-wise copy permutations multiplies their local permutations. -/
theorem sitePerm_mul (g h : Fin n → Equiv.Perm (Fin k)) :
    sitePerm q g * sitePerm q h = sitePerm q (fun j => g j * h j) := by
  refine (LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k)).injective ?_
  simp only [LinearMap.toMatrix_mul, sitePerm, LinearMap.toMatrix_toLin]
  rw [Matrix.submatrix_mul_equiv, ← map_mul]
  congr 2

/-- Taking the adjoint in matrix coordinates inverts every local copy permutation. -/
theorem toMatrix_sitePerm_conjTranspose {q n k : ℕ}
    (g : Fin n → Equiv.Perm (Fin k)) :
    (LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) (sitePerm q g))ᴴ =
      LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) (sitePerm q (fun j => (g j)⁻¹)) := by
  simp only [sitePerm, LinearMap.toMatrix_toLin, Matrix.conjTranspose_submatrix,
    Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix, inv_inv]
  rfl

/-- The trace factors over physical sites after regrouping the copy coordinates. -/
private theorem trace_sitePerm (g : Fin n → Equiv.Perm (Fin k)) :
    (LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) (sitePerm q g)).trace =
      ∏ j, (LinearMap.toMatrix (tensorBasis q k) (tensorBasis q k) (permOp q (g j))).trace := by
  classical
  let e : (Fin k → Fin (q ^ n)) ≃ (Fin n → Fin k → Fin q) :=
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm).trans (Equiv.piComm _)
  have hentry (I : Fin k → Fin (q ^ n)) :
      LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) (sitePerm q g) I I =
        if ∀ j c, e I j c =
          e I j ((g j).symm c) then 1 else 0 := by
    have h := endVec_sitePerm_apply (q := q) g (I, I)
    simp only [endVec_apply] at h
    exact h
  calc
    _ = ∑ I : Fin k → Fin (q ^ n),
        if ∀ j c, e I j c =
          e I j ((g j).symm c) then (1 : ℂ) else 0 := by
      exact Finset.sum_congr rfl fun I _ => hentry I
    _ = ∑ I : Fin n → Fin k → Fin q,
        ∏ j, if I j = I j ∘ (g j).symm then (1 : ℂ) else 0 := by
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Fintype.prod_boole]
      congr 1
      simp only [funext_iff]
      rfl
    _ = ∏ j, ∑ I : Fin k → Fin q,
        if I = I ∘ (g j).symm then (1 : ℂ) else 0 := by
      symm
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin k → Fin q)))
          (fun j I => if I = I ∘ (g j).symm then (1 : ℂ) else 0))
    _ = _ := by
      exact Finset.prod_congr rfl fun j _ => Finset.sum_congr rfl fun I _ =>
        (endVec_permOp_apply (g j) (I, I)).symm.trans (endVec_apply (permOp q (g j)) (I, I))

/-- **Gram factorization.** The Hilbert–Schmidt overlap of two site permutations is a
product over sites of single-site Weingarten Gram entries, at the local dimension `q`. -/
theorem inner_endVec_sitePerm (a b : Fin n → Equiv.Perm (Fin k)) :
    (inner ℂ (endVec (sitePerm q a)) (endVec (sitePerm q b)) : ℂ) =
      ∏ j : Fin n, weingartenGram q k (a j) (b j) := by
  rw [inner_endVec_endVec, toMatrix_sitePerm_conjTranspose,
    ← LinearMap.toMatrix_mul, sitePerm_mul, trace_sitePerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [weingartenGram, ← permOp_mul]
  exact (LinearMap.trace_eq_matrix_trace ℂ (tensorBasis q k) _).symm

end SchurWeyl.Circuits

end
