/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.GramMatrix

import LeanHaar.Weingarten

/-!
# Weingarten calculus: the Gram matrix and the unique solution for `k ≤ d`

`LeanHaar.Weingarten` proves that the Weingarten linear system
```
  Tr(V_d^†(σ) O) = ∑_{π ∈ S_k} c_π · Tr(V_d^†(σ) V_d(π))   for all σ ∈ S_k
```
has a solution for every `d` and `k`. This file names the matrix of that system and proves
that it is invertible when `k ≤ d`. The solution is then unique: the inverse matrix applied
to the trace pairings on the right-hand side.

## Main definitions

* `SchurWeyl.weingartenGram`: the matrix of the system, with entries `Tr(V_d^†(σ) V_d(π))`.

## Main statements

* `SchurWeyl.linearIndependent_permOp`: for `k ≤ d` the permutation operators are linearly
  independent.
* `SchurWeyl.weingartenGram_eq_gram`: `weingartenGram d k` is the Gram matrix `Matrix.gram` of
  the vectorized permutation operators.
* `SchurWeyl.weingartenGram_eq_card`: the entry at `(σ, π)` is the number of index functions
  `J` with `J ∘ σ⁻¹ = J ∘ π⁻¹`.
* `SchurWeyl.weingartenGram_det_ne_zero`: for `k ≤ d` the matrix `weingartenGram d k` is
  invertible.
* `SchurWeyl.weingarten_solution_iff`: for `k ≤ d`, a vector `c` solves the system with
  right-hand side `b` if and only if `c = (weingartenGram d k)⁻¹ *ᵥ b`.
* `SchurWeyl.weingarten_solution_unique`: for `k ≤ d` the Weingarten system has exactly one
  solution.

## Implementation notes

General facts about Gram matrices come from `Mathlib.Analysis.InnerProductSpace.GramMatrix`.
The inner product space is the Euclidean space of matrix entries that `matrixVec` maps into, where
the Hilbert-Schmidt pairing `Tr(A^† B)` is the standard inner product
(`SchurWeyl.inner_matrixVec_matrixVec`, and `SchurWeyl.inner_matrixVec_perm_eq_trace` for `A = V_d(σ)`).

`weingarten_solution_iff` states the system as a family of sums with the factors in the order
`c π * weingartenGram d k σ π`. This is the form in which
the abstract solvability and Haar coefficient theorems produce it, so their output can be passed to `(weingarten_solution_iff h).mp` as it stands.
-/

noncomputable section

open scoped InnerProductSpace Matrix TensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-! ### Linear independence of the permutation operators for `k ≤ d` -/

/-- Matrix entries of a permutation operator in the computational basis: `V_d(σ)` sends
`e_J` to `e_{J ∘ σ⁻¹}`, so its `(I, J)` entry is `1` if `I = J ∘ σ⁻¹` and `0` otherwise. -/
theorem matrixVec_permMatrix_apply (σ : Equiv.Perm (Fin k))
    (p : (Fin k → Fin d) × (Fin k → Fin d)) :
    matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))) p =
      if p.1 = p.2 ∘ σ.symm then 1 else 0 := by
  rw [← toMatrix_permOp, matrixVec_apply]
  exact toMatrix_permOp_apply σ p.1 p.2

/-- For `k ≤ d` the vectorized permutation operators `matrixVec (V_d(σ))` are linearly
independent in the Euclidean space of matrix entries.

Since `k ≤ d` there is an injective index function `J : Fin k → Fin d`. The entry of
`V_d(σ)` at the coordinate `(J ∘ τ⁻¹, J)` is `1` if `σ = τ` and `0` otherwise, so reading a
vanishing combination `∑ σ, g σ • matrixVec (V_d(σ)) = 0` at that coordinate gives `g τ = 0`. -/
theorem linearIndependent_matrixVec_permMatrix (h : k ≤ d) :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) =>
      matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))))) := by
  obtain ⟨J, hJ⟩ : ∃ J : Fin k → Fin d, Function.Injective J :=
    ⟨Fin.castLE h, Fin.castLE_injective h⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg τ
  -- As `J` is injective, the coordinate `(J ∘ τ⁻¹, J)` meets only the entry of `V_d(τ)`.
  have hJτ (σ : Equiv.Perm (Fin k)) : J ∘ τ.symm = J ∘ σ.symm ↔ τ = σ := by
    rw [hJ.comp_left.eq_iff, DFunLike.coe_fn_eq, Equiv.symm_bijective.injective.eq_iff]
  calc g τ = (∑ σ, g σ •
        matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))))
        (J ∘ τ.symm, J) := by
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
          matrixVec_permMatrix_apply]
        simp [hJτ]
    _ = 0 := by rw [hg, PiLp.zero_apply]

/-- For `k ≤ d` the permutation operators `V_d(σ)` are linearly independent in
`End((ℂ^d)^{⊗k})`, because their matrices have linearly independent vectorizations. -/
theorem linearIndependent_permOp (h : k ≤ d) :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => permOp d σ) := by
  let b := Basis.piTensorProduct (fun (_ : Fin k) => Pi.basisFun ℂ (Fin d))
  have hi := linearIndependent_matrixVec_permMatrix (d := d) h
  simp only [← toMatrix_permOp] at hi
  exact .of_comp
    (matrixVec.toLinearMap.comp (LinearMap.toMatrix b b).toLinearMap)
    hi

/-! ### The Weingarten Gram matrix -/

/-- The **Weingarten Gram matrix**: `weingartenGram d k σ π = Tr(V_d^†(σ) V_d(π))`. -/
def weingartenGram (d k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  fun σ π => LinearMap.trace ℂ (TensorPower ℂ k (Fin d → ℂ)) (permOp d σ⁻¹ ∘ₗ permOp d π)

/-- The Gram entries are the matrix trace pairings `G[σ,π] = Tr(P_{σ⁻¹} P_π)`. -/
theorem weingartenGram_eq_trace_permMatrix {k : ℕ} (σ π : Equiv.Perm (Fin k)) :
    weingartenGram d k σ π =
      ((Matrix.permMatrixHom ((σ⁻¹).arrowCongr (Equiv.refl (Fin d))) :
        Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) *
        Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d)))).trace := by
  let b := Basis.piTensorProduct (fun (_ : Fin k) => Pi.basisFun ℂ (Fin d))
  rw [weingartenGram, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.toMatrix_comp b b b,
    toMatrix_permOp, toMatrix_permOp]

/-- The Weingarten Gram matrix is the Gram matrix of the vectorized permutation operators.
This identity transfers Mathlib's results on `Matrix.gram` to `weingartenGram`. -/
theorem weingartenGram_eq_gram :
    weingartenGram d k = Matrix.gram ℂ fun σ : Equiv.Perm (Fin k) =>
      matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))) := by
  ext σ π
  change _ = ⟪matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))),
    matrixVec (Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d))))⟫_ℂ
  rw [← toMatrix_permOp, ← toMatrix_permOp]
  exact (inner_matrixVec_perm_eq_trace σ (permOp d π)).symm

/-- Closed form of the Gram-matrix entries: `Tr(V_d^†(σ) V_d(π))` is the number of index
functions `J : Fin k → Fin d` with `J ∘ σ⁻¹ = J ∘ π⁻¹`. The condition is decidable, so the
entries can be evaluated for concrete `d` and `k`. Such a `J` is constant on the cycles of
`σ⁻¹π`, so the count is `d ^ c`, where `c` is the number of cycles of `σ⁻¹π` including fixed
points. That form is not proved here.

The entry is the Hilbert-Schmidt inner product of `V_d(σ)` and `V_d(π)`, a sum over the
coordinates `(I, J)` of products of two `0`/`1` matrix entries. A product is `1` exactly
when `I = J ∘ σ⁻¹` and `I = J ∘ π⁻¹`. -/
theorem weingartenGram_eq_card (σ π : Equiv.Perm (Fin k)) :
    weingartenGram d k σ π =
      (Fintype.card {J : Fin k → Fin d // J ∘ σ.symm = J ∘ π.symm} : ℂ) := by
  calc weingartenGram d k σ π
      = ⟪matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))),
          matrixVec (Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d))))⟫_ℂ := by
        rw [weingartenGram_eq_gram]
        rfl
    _ = ∑ J : Fin k → Fin d, ∑ I : Fin k → Fin d,
          (if I = J ∘ σ.symm then 1 else 0) * (if I = J ∘ π.symm then 1 else 0) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
        simp only [matrixVec_permMatrix_apply, RCLike.inner_apply, MonoidWithZeroHom.map_ite_one_zero,
          mul_comm]
    _ = ∑ J : Fin k → Fin d, if J ∘ σ.symm = J ∘ π.symm then 1 else 0 := by
        simp only [boole_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = Fintype.card {J : Fin k → Fin d // J ∘ σ.symm = J ∘ π.symm} := by
        rw [Finset.sum_boole, Fintype.card_subtype]

/-- The diagonal entries of the Weingarten Gram matrix are `Tr(1) = d ^ k`. -/
@[simp]
theorem weingartenGram_apply_self (σ : Equiv.Perm (Fin k)) :
    weingartenGram d k σ σ = (d : ℂ) ^ k := by
  simp [weingartenGram_eq_card]

/-- For `k ≤ d` the Weingarten Gram matrix is invertible. -/
theorem weingartenGram_det_ne_zero (h : k ≤ d) : (weingartenGram d k).det ≠ 0 := by
  rw [weingartenGram_eq_gram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (linearIndependent_matrixVec_permMatrix h)

/-! ### The Weingarten system and its unique solution for `k ≤ d` -/

/-- For `k ≤ d`, a coefficient vector `c` solves the linear system with matrix
`weingartenGram d k` and right-hand side `b` if and only if `c = (weingartenGram d k)⁻¹ *ᵥ b`.

Taking `b σ = Tr(V_d^†(σ) O)` gives the Weingarten system. The equations produced by
`weingarten_linear_system_solvable` and `weingarten_moment_haar` are the left-hand side
up to unfolding `weingartenGram`, so `(weingarten_solution_iff h).mp` applies to them. -/
theorem weingarten_solution_iff (h : k ≤ d) {b c : Equiv.Perm (Fin k) → ℂ} :
    (∀ σ, b σ = ∑ π, c π * weingartenGram d k σ π) ↔ c = (weingartenGram d k)⁻¹ *ᵥ b := by
  have hdet : IsUnit (weingartenGram d k).det := (weingartenGram_det_ne_zero h).isUnit
  have hmul :
      (∀ σ, b σ = ∑ π, c π * weingartenGram d k σ π) ↔ b = weingartenGram d k *ᵥ c := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For `k ≤ d` the Weingarten system has exactly one solution. By `weingarten_solution_iff`
its solution is the inverse Gram matrix applied to `σ ↦ Tr(V_d^†(σ) O)`. -/
theorem weingarten_solution_unique (h : k ≤ d) (O : Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ))) :
    ∃! c : Equiv.Perm (Fin k) → ℂ, ∀ σ : Equiv.Perm (Fin k),
      LinearMap.trace ℂ (⨂[ℂ]^k (Fin d → ℂ)) (permOp d σ⁻¹ ∘ₗ O) =
        ∑ π : Equiv.Perm (Fin k), c π * weingartenGram d k σ π :=
  ⟨_, (weingarten_solution_iff h).mpr rfl, fun _ hc => (weingarten_solution_iff h).mp hc⟩

end SchurWeyl

end
