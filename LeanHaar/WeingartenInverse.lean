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
has a solution for every `d` and `k`. This file names the matrix and the right-hand side of
that system and proves that the matrix is invertible when `k ≤ d`. The solution is then
unique, and it is the inverse matrix applied to the right-hand side.

## Main definitions

* `SchurWeyl.endVecEquiv`: the vectorization `SchurWeyl.endVec` as a linear equivalence.
* `SchurWeyl.weingartenGram`: the matrix of the system, with entries `Tr(V_d^†(σ) V_d(π))`.
* `SchurWeyl.weingartenVec`: the right-hand side `σ ↦ Tr(V_d^†(σ) O)`.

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
The inner product space is the Euclidean space of matrix entries that `endVec` maps into, where
the Hilbert-Schmidt pairing `Tr(A^† B)` is the standard inner product
(`SchurWeyl.inner_endVec_endVec`, and `SchurWeyl.inner_endVec_perm_eq_trace` for `A = V_d(σ)`).

`weingarten_solution_iff` states the system as a family of sums with the factors in the order
`c π * weingartenGram d k σ π`. This is the form in which
`SchurWeyl.weingarten_linear_system_solvable` and `SchurWeyl.weingarten_moment_haar` produce
it, so their output can be passed to `(weingarten_solution_iff h).mp` as it stands.
-/

noncomputable section

open scoped InnerProductSpace Matrix

namespace SchurWeyl

variable {d k : ℕ}

/-! ### Vectorization as a linear equivalence -/

/-- The vectorization `endVec` as a linear equivalence from operators on `(ℂ^d)^{⊗k}` to the
Euclidean space of matrix entries. It supplies the injectivity, the surjectivity and the
inverse of `endVec`. -/
def endVecEquiv (d k : ℕ) :
    Module.End ℂ (TensV d k) ≃ₗ[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) :=
  toEndMatrix d k ≪≫ₗ (Matrix.ofLinearEquiv ℂ).symm ≪≫ₗ
    (LinearEquiv.curry ℂ ℂ _ _).symm ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

theorem endVecEquiv_apply (O : Module.End ℂ (TensV d k)) : endVecEquiv d k O = endVec O :=
  rfl

/-- `endVec` commutes with scalar multiplication. -/
theorem endVec_smul (a : ℂ) (O : Module.End ℂ (TensV d k)) :
    endVec (a • O) = a • endVec O :=
  map_smul (endVecEquiv d k) a O

/-- `endVec` commutes with finite sums. -/
theorem endVec_sum {ι : Type*} (s : Finset ι) (O : ι → Module.End ℂ (TensV d k)) :
    endVec (∑ i ∈ s, O i) = ∑ i ∈ s, endVec (O i) :=
  map_sum (endVecEquiv d k) O s

/-! ### Linear independence of the permutation operators for `k ≤ d` -/

/-- Matrix entries of a permutation operator in the computational basis: `V_d(σ)` sends
`e_J` to `e_{J ∘ σ⁻¹}`, so its `(I, J)` entry is `1` if `I = J ∘ σ⁻¹` and `0` otherwise. -/
theorem endVec_permOp_apply (σ : Equiv.Perm (Fin k)) (p : (Fin k → Fin d) × (Fin k → Fin d)) :
    endVec (permOp d σ) p = if p.1 = p.2 ∘ σ.symm then 1 else 0 :=
  toEndMatrix_permAction σ p.1 p.2

/-- For `k ≤ d` the vectorized permutation operators `endVec (V_d(σ))` are linearly
independent in the Euclidean space of matrix entries.

Since `k ≤ d` there is an injective index function `J : Fin k → Fin d`. The entry of
`V_d(σ)` at the coordinate `(J ∘ τ⁻¹, J)` is `1` if `σ = τ` and `0` otherwise, so reading a
vanishing combination `∑ σ, g σ • endVec (V_d(σ)) = 0` at that coordinate gives `g τ = 0`. -/
theorem linearIndependent_endVec_permOp (h : k ≤ d) :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => endVec (permOp d σ)) := by
  obtain ⟨J, hJ⟩ : ∃ J : Fin k → Fin d, Function.Injective J :=
    ⟨Fin.castLE h, Fin.castLE_injective h⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg τ
  -- As `J` is injective, the coordinate `(J ∘ τ⁻¹, J)` meets only the entry of `V_d(τ)`.
  have hJτ (σ : Equiv.Perm (Fin k)) : J ∘ τ.symm = J ∘ σ.symm ↔ τ = σ := by
    rw [hJ.comp_left.eq_iff, DFunLike.coe_fn_eq, Equiv.symm_bijective.injective.eq_iff]
  calc g τ = (∑ σ, g σ • endVec (permOp d σ)) (J ∘ τ.symm, J) := by
        simp [endVec_permOp_apply, hJτ]
    _ = 0 := by rw [hg, PiLp.zero_apply]

/-- For `k ≤ d` the permutation operators `V_d(σ)` are linearly independent in
`End((ℂ^d)^{⊗k})`, because their vectorizations are and `endVec` is linear. -/
theorem linearIndependent_permOp (h : k ≤ d) :
    LinearIndependent ℂ (fun σ : Equiv.Perm (Fin k) => permOp d σ) :=
  .of_comp (endVecEquiv d k).toLinearMap (linearIndependent_endVec_permOp h)

/-! ### The Weingarten Gram matrix -/

/-- The **Weingarten Gram matrix**: `weingartenGram d k σ π = Tr(V_d^†(σ) V_d(π))`. -/
def weingartenGram (d k : ℕ) : Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℂ :=
  fun σ π => LinearMap.trace ℂ (TensV d k) (permDual d σ ∘ₗ permOp d π)

/-- The Weingarten Gram matrix is the Gram matrix of the vectorized permutation operators.
This identity transfers Mathlib's results on `Matrix.gram` to `weingartenGram`. -/
theorem weingartenGram_eq_gram :
    weingartenGram d k = Matrix.gram ℂ fun σ : Equiv.Perm (Fin k) => endVec (permOp d σ) :=
  Matrix.ext fun σ π => (inner_endVec_perm_eq_trace σ (permOp d π)).symm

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
      = ⟪endVec (permOp d σ), endVec (permOp d π)⟫_ℂ :=
        (inner_endVec_perm_eq_trace σ (permOp d π)).symm
    _ = ∑ J : Fin k → Fin d, ∑ I : Fin k → Fin d,
          (if I = J ∘ σ.symm then 1 else 0) * (if I = J ∘ π.symm then 1 else 0) := by
        rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
        simp only [endVec_permOp_apply, RCLike.inner_apply, MonoidWithZeroHom.map_ite_one_zero,
          mul_comm]
    _ = ∑ J : Fin k → Fin d, if J ∘ σ.symm = J ∘ π.symm then 1 else 0 := by
        simp only [boole_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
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
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (linearIndependent_endVec_permOp h)

/-! ### The Weingarten system and its unique solution for `k ≤ d` -/

/-- The **Weingarten target vector**: `weingartenVec d k O σ = Tr(V_d^†(σ) O)`. -/
def weingartenVec (d k : ℕ) (O : Module.End ℂ (TensV d k)) : Equiv.Perm (Fin k) → ℂ :=
  fun σ => LinearMap.trace ℂ (TensV d k) (permDual d σ ∘ₗ O)

/-- For `k ≤ d`, a coefficient vector `c` solves the linear system with matrix
`weingartenGram d k` and right-hand side `b` if and only if `c = (weingartenGram d k)⁻¹ *ᵥ b`.

With `b = weingartenVec d k O` this is the Weingarten system. The equations produced by
`weingarten_linear_system_solvable` and `weingarten_moment_haar`,
`∀ σ, Tr(V_d^†(σ) O) = ∑ π, c π * Tr(V_d^†(σ) V_d(π))`, are the left-hand side up to unfolding
`weingartenVec` and `weingartenGram`, so `(weingarten_solution_iff h).mp` applies to them.
When the type of the result is not given, `b` is inferred in unfolded form, as
`fun σ => Tr(V_d^†(σ) O)`. State the result type or pass `(b := weingartenVec d k O)` to
obtain `weingartenVec d k O`. -/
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
it is `(weingartenGram d k)⁻¹ *ᵥ weingartenVec d k O`. -/
theorem weingarten_solution_unique (h : k ≤ d) (O : Module.End ℂ (TensV d k)) :
    ∃! c : Equiv.Perm (Fin k) → ℂ, ∀ σ : Equiv.Perm (Fin k),
      weingartenVec d k O σ = ∑ π : Equiv.Perm (Fin k), c π * weingartenGram d k σ π :=
  ⟨_, (weingarten_solution_iff h).mpr rfl, fun _ hc => (weingarten_solution_iff h).mp hc⟩

end SchurWeyl

end
