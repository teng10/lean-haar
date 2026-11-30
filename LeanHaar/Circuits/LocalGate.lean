/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Placing a unitary on ordered sites

`placeUnitary` extends a local unitary by identity on the complementary configurations.
Its entry formula records both the order of the chosen sites and the untouched sites.
-/
noncomputable section
open scoped Matrix Kronecker
namespace SchurWeyl.Circuits

/-- Act by the local unitary and by identity on the complementary configurations. -/
def placeUnitary {s n : ℕ} (q : ℕ) (sites : Fin s ↪ Fin n) :
    Matrix.unitaryGroup (Fin (q ^ s)) ℂ →ₜ* Matrix.unitaryGroup (Fin (q ^ n)) ℂ :=
  let C := {i : Fin n // i ∉ Set.range sites} → Fin q
  let e : Fin (q ^ n) ≃ Fin (q ^ s) × C :=
    finFunctionFinEquiv.symm.trans
      ((Equiv.piEquivPiSubtypeProd (· ∈ Set.range sites) (fun _ : Fin n => Fin q)).trans
        (((Equiv.arrowCongr (Equiv.ofInjective sites sites.injective).symm
          (Equiv.refl (Fin q))).trans finFunctionFinEquiv).prodCongr (Equiv.refl _)))
  { toFun := fun U => ⟨(U.val ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e, by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv]
      change ((star (U.val ⊗ₖ (1 : Matrix C C ℂ)) *
        (U.val ⊗ₖ (1 : Matrix C C ℂ))).submatrix e e) = 1
      have h1 : (1 : Matrix C C ℂ) ∈ Matrix.unitaryGroup C ℂ := one_mem _
      rw [(Matrix.kronecker_mem_unitary U.property h1).1, Matrix.submatrix_one_equiv]⟩
    map_one' := by
      apply Subtype.ext
      change ((1 : Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ) ⊗ₖ
        (1 : Matrix C C ℂ)).submatrix e e = 1
      rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    map_mul' := fun U V => by
      apply Subtype.ext
      change ((U.val * V.val) ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e =
        (U.val ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e *
          (V.val ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one]
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      change Continuous (fun U : Matrix.unitaryGroup (Fin (q ^ s)) ℂ =>
        U.val (e i).1 (e j).1 * (1 : Matrix C C ℂ) (e i).2 (e j).2)
      exact (continuous_subtype_val.matrix_elem _ _).mul continuous_const }

/-- In configuration coordinates, placement restricts the input to its ordered sites
and preserves every complementary site. Site zero is the least significant digit. -/
theorem placeUnitary_apply {s n : ℕ} (q : ℕ) (sites : Fin s ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (x y : Fin n → Fin q) :
    placeUnitary q sites U (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      U (finFunctionFinEquiv (x ∘ sites)) (finFunctionFinEquiv (y ∘ sites)) *
        if (∀ i, i ∉ Set.range sites → x i = y i) then 1 else 0 := by
  classical
  change U
    (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (finFunctionFinEquiv x) (sites a)))
    (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (finFunctionFinEquiv y) (sites a))) *
    (1 : Matrix ({i : Fin n // i ∉ Set.range sites} → Fin q)
      ({i : Fin n // i ∉ Set.range sites} → Fin q) ℂ)
        (fun i => finFunctionFinEquiv.symm (finFunctionFinEquiv x) i)
        (fun i => finFunctionFinEquiv.symm (finFunctionFinEquiv y) i) = _
  simp only [Equiv.symm_apply_apply]
  rw [Matrix.one_apply]
  congr 1
  apply if_congr
  · simp only [funext_iff, Subtype.forall, Equiv.symm_apply_apply]
  · rfl
  · rfl

/-- Placement has zero entries whenever a complementary site changes. -/
theorem placeUnitary_apply_eq_zero {s n : ℕ} (q : ℕ) (sites : Fin s ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (x y : Fin n → Fin q)
    (i : Fin n) (hi : i ∉ Set.range sites) (h : x i ≠ y i) :
    placeUnitary q sites U (finFunctionFinEquiv x) (finFunctionFinEquiv y) = 0 := by
  rw [placeUnitary_apply, if_neg (fun hxy => h (hxy i hi)), mul_zero]

/-- Taking the adjoint commutes with placement. -/
@[simp] theorem placeUnitary_star {s n : ℕ} (q : ℕ) (sites : Fin s ↪ Fin n)
    (U : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) :
    placeUnitary q sites (star U) = star (placeUnitary q sites U) := by
  simpa only [_root_.Unitary.star_eq_inv] using map_inv (placeUnitary q sites) U

end SchurWeyl.Circuits
end
