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

/-- Read replicated register coordinates site by site, without changing the register encoding. -/
private def copySiteEquiv (q n k : ℕ) :
    (Fin k → Fin (q ^ n)) ≃ (Fin n → Fin k → Fin q) :=
  (Equiv.arrowCongr (Equiv.refl (Fin k))
    (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q))).trans
    (Equiv.piComm (fun _ : Fin k => fun _ : Fin n => Fin q))

/-- The copy permutation matrix in coordinates grouped by register site. -/
private def sitePermMatrix (q : ℕ) (g : Fin n → Equiv.Perm (Fin k)) :
    Matrix (Fin n → Fin k → Fin q) (Fin n → Fin k → Fin q) ℂ :=
  Matrix.permMatrixHom (R := ℂ)
    (Equiv.piCongrRight (fun j => (g j).arrowCongr (Equiv.refl (Fin q))))

private theorem sitePermMatrix_apply (g : Fin n → Equiv.Perm (Fin k))
    (I J : Fin n → Fin k → Fin q) :
    sitePermMatrix q g I J = if ∀ j, I j = J j ∘ (g j).symm then 1 else 0 := by
  classical
  simp only [sitePermMatrix, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  congr 1
  exact propext funext_iff

/-- The operator on `k` copies of an `n`-site register that permutes the copies of site `j`
by `g j`. -/
def sitePerm (q : ℕ) (g : Fin n → Equiv.Perm (Fin k)) : Module.End ℂ (TensV (q ^ n) k) :=
  (toEndMatrix (q ^ n) k).symm
    ((sitePermMatrix q g).submatrix
      (copySiteEquiv q n k) (copySiteEquiv q n k))

private theorem toEndMatrix_sitePerm (g : Fin n → Equiv.Perm (Fin k)) :
    toEndMatrix (q ^ n) k (sitePerm q g) =
      (sitePermMatrix q g).submatrix
        (copySiteEquiv q n k) (copySiteEquiv q n k) :=
  (toEndMatrix (q ^ n) k).apply_symm_apply _

/-- Entries of the vectorized site permutation, in the register's own coordinates. -/
theorem endVec_sitePerm_apply (g : Fin n → Equiv.Perm (Fin k))
    (p : (Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :
    endVec (sitePerm q g) p =
      if ∀ j c,
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (p.1 c) j =
        (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)) (p.2 ((g j).symm c)) j
      then 1 else 0 := by
  rw [endVec_apply, toEndMatrix_sitePerm, Matrix.submatrix_apply, sitePermMatrix_apply]
  refine if_congr ⟨fun h j c => congrFun (h j) c, fun h j => funext fun c => h j c⟩ rfl rfl

/-- Applying one copy permutation at every site is the global copy permutation. -/
theorem sitePerm_const (σ : Equiv.Perm (Fin k)) :
    sitePerm q (fun _ : Fin n => σ) = permOp (q ^ n) σ := by
  apply endVec.injective
  ext p
  rw [endVec_sitePerm_apply, endVec_apply]
  simp only [permOp, toEndMatrix_permAction]
  refine if_congr ⟨fun h => funext fun c =>
    (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q)).injective
      (funext fun j => h j c),
    fun h j c => by rw [h]; rfl⟩ rfl rfl

/-- The identity permutation at every site acts as the identity. -/
theorem sitePerm_one : sitePerm q (fun _ : Fin n => (1 : Equiv.Perm (Fin k))) = 1 := by
  simpa only [permOp_one] using (sitePerm_const (q := q) (n := n) (1 : Equiv.Perm (Fin k)))

/-- Composing site-wise copy permutations multiplies their local permutations. -/
theorem sitePerm_mul (g h : Fin n → Equiv.Perm (Fin k)) :
    sitePerm q g * sitePerm q h = sitePerm q (fun j => g j * h j) := by
  refine (toEndMatrix (q ^ n) k).injective ?_
  rw [toEndMatrix_mul, toEndMatrix_sitePerm, toEndMatrix_sitePerm, toEndMatrix_sitePerm,
    Matrix.submatrix_mul_equiv]
  unfold sitePermMatrix
  rw [← map_mul]
  congr 2

private theorem trace_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℂ) (e : m ≃ n) : (A.submatrix e e).trace = A.trace :=
  Equiv.sum_comp e fun j => A j j

private theorem trace_sitePermutationMatrix_inner_sum (a b : Fin n → Equiv.Perm (Fin k))
    (I : Fin n → Fin k → Fin q) :
    ∑ J : Fin n → Fin k → Fin q, star (sitePermMatrix q a J I) *
      sitePermMatrix q b J I
      = ∏ j : Fin n, (if I j ∘ (a j).symm = I j ∘ (b j).symm then (1 : ℂ) else 0) := by
  classical
  have hzero : ∀ J : Fin n → Fin k → Fin q, J ≠ (fun j => I j ∘ (a j).symm) →
      star (sitePermMatrix q a J I) *
        sitePermMatrix q b J I = 0 := by
    intro J hJ
    have : sitePermMatrix q a J I = 0 := by
      rw [sitePermMatrix_apply, if_neg]
      exact fun hI => hJ (funext fun j => hI j)
    rw [this, star_zero, zero_mul]
  rw [Finset.sum_eq_single ((fun j => I j ∘ (a j).symm)) (fun J _ hJ => hzero J hJ)
    (fun h => absurd (Finset.mem_univ _) h)]
  have hone : sitePermMatrix q a (fun j => I j ∘ (a j).symm) I = 1 := by
    rw [sitePermMatrix_apply, if_pos]
    exact fun j => rfl
  rw [hone, star_one, one_mul, sitePermMatrix_apply, Fintype.prod_boole]
  congr 1

private theorem sum_indicator_eq_gram (σ π : Equiv.Perm (Fin k)) :
    ∑ x : Fin k → Fin q, (if x ∘ σ.symm = x ∘ π.symm then (1 : ℂ) else 0)
      = weingartenGram q k σ π := by
  classical
  rw [weingartenGram_eq_card, Finset.sum_boole, Fintype.card_subtype]

private theorem trace_sitePermutationMatrix (a b : Fin n → Equiv.Perm (Fin k)) :
    ((sitePermMatrix q a)ᴴ * sitePermMatrix q b).trace =
      ∏ j : Fin n, weingartenGram q k (a j) (b j) := by
  classical
  have hsum : ((sitePermMatrix q a)ᴴ * sitePermMatrix q b).trace
      = ∑ I : Fin n → Fin k → Fin q, ∑ J : Fin n → Fin k → Fin q,
          star (sitePermMatrix q a J I) *
            sitePermMatrix q b J I := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsum]
  simp only [trace_sitePermutationMatrix_inner_sum a b]
  have hfactor := Finset.prod_univ_sum
    (fun _ : Fin n => (Finset.univ : Finset (Fin k → Fin q)))
    (fun j x => if x ∘ (a j).symm = x ∘ (b j).symm then (1 : ℂ) else 0)
  rw [Fintype.piFinset_univ] at hfactor
  rw [← hfactor]
  exact Finset.prod_congr rfl fun j _ => sum_indicator_eq_gram (a j) (b j)

/-- **Gram factorization.** The Hilbert–Schmidt overlap of two site permutations is a
product over sites of single-site Weingarten Gram entries, at the local dimension `q`. -/
theorem inner_endVec_sitePerm (a b : Fin n → Equiv.Perm (Fin k)) :
    (inner ℂ (endVec (sitePerm q a)) (endVec (sitePerm q b)) : ℂ) =
      ∏ j : Fin n, weingartenGram q k (a j) (b j) := by
  rw [inner_endVec_endVec, toEndMatrix_sitePerm, toEndMatrix_sitePerm,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, trace_sitePermutationMatrix]

/-- Taking the adjoint in matrix coordinates inverts every local copy permutation. -/
theorem toEndMatrix_sitePerm_conjTranspose {q n k : ℕ}
    (g : Fin n → Equiv.Perm (Fin k)) :
    (toEndMatrix (q ^ n) k (sitePerm q g))ᴴ =
      toEndMatrix (q ^ n) k (sitePerm q (fun j => (g j)⁻¹)) := by
  rw [toEndMatrix_sitePerm, toEndMatrix_sitePerm, Matrix.conjTranspose_submatrix]
  simp only [sitePermMatrix, Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix, inv_inv]
  rfl

end SchurWeyl.Circuits

end
