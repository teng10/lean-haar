/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.UnitaryGroup

import LeanHaar.TensorPower.Swap

/-!
# Traces of tensor products of matrices and of tensor powers of operators

The quantum machine learning and classical-shadow applications share elementary
linear algebra on the tensor power `(ℂ^d)^{⊗k}`: the two trace formulas

* `Tr(A₀ ⊗ ⋯ ⊗ A_{k-1}) = Tr A₀ ⋯ Tr A_{k-1}`, hence `Tr(g^{⊗k}) = (Tr g)^k`,
* the swap identity `Tr(𝔽 (A ⊗ B)) = Tr(A B)`, hence `Tr(𝔽 g^{⊗2}) = Tr(g ∘ g)`,

and related coordinate contractions. They are proved here once, for matrices,
and transferred to endomorphisms through the matrix `LinearMap.toMatrix' g` of `g` in the
computational basis. The operators `SchurWeyl.tensorOp` and `SchurWeyl.tensorPow` come from
`LeanHaar.TensorPower.Matrix` and the swap operator from `LeanHaar.TensorPower.Swap`. This
file uses no Haar integral and no moment formula; the action of conjugation on tensor
products, `SchurWeyl.actOn_tensorOp`, is in `LeanHaar.Haar`.

## Main definitions

* `SchurWeyl.conjBy`: the unitary conjugate `U† M U` of a matrix.

## Main results

* `SchurWeyl.trace_tensorOp`, `SchurWeyl.trace_tensorOp_two`,
  `SchurWeyl.trace_swap_comp_tensorOp`: the traces of tensor products of matrices.
* `SchurWeyl.trace_diagAction`, `SchurWeyl.trace_swap_comp_diagAction`: the same traces for the
  tensor powers `g^{⊗k}` of an endomorphism.
* `SchurWeyl.trace_comp_eq_sum`: the trace of a composition on `ℂ^d`, in matrix entries.
* `SchurWeyl.trace_comp_mul_toMatrix'`: the Born-weighted operator `Tr(ρ S) · S` is, entrywise,
  the contraction of `S^{⊗2}` against `ρ` in the first tensor factor.
-/

noncomputable section

open Matrix

namespace SchurWeyl

variable {d k : ℕ}

/-! ### Unitary conjugation of a matrix -/

/-- The unitary conjugate `U† M U` of a matrix. -/
def conjBy (U : Matrix.unitaryGroup (Fin d) ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  star (U : Matrix (Fin d) (Fin d) ℂ) * M * (U : Matrix (Fin d) (Fin d) ℂ)

/-! ### Traces of tensor products of matrices -/

/-- `Tr(A₀ ⊗ ⋯ ⊗ A_{k-1}) = Tr A₀ ⋯ Tr A_{k-1}`. -/
theorem trace_tensorOp (f : Fin k → Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (TensV d k) (tensorOp f) = ∏ m : Fin k, (f m).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis d k)]
  have h : Matrix.trace (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (tensorOp f))
      = ∑ I : Fin k → Fin d, ∏ m : Fin k, f m (I m) (I m) := by
    simp [Matrix.trace, Matrix.diag, ← toMatrix_tensorOp]
  rw [h]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-! ### The swap operator -/

/-- **Swap trick**: `Tr(𝔽 (A ⊗ B)) = Tr(A B)`. -/
theorem trace_swap_comp_tensorOp (f : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (TensV d 2) (𝔽 d ∘ₗ tensorOp f) = (f 0 * f 1).trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis d 2)]
  have hcomp : LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (𝔽 d ∘ₗ tensorOp f)
      = LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (𝔽 d) * LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (tensorOp f) := LinearMap.toMatrix_comp _ _ _ _ _
  rw [hcomp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hinner : ∀ I : Fin 2 → Fin d,
      (∑ J : Fin 2 → Fin d, LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (𝔽 d) I J * LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (tensorOp f) J I)
        = f 0 (I 1) (I 0) * f 1 (I 0) (I 1) := by
    intro I
    rw [Finset.sum_eq_single (I ∘ Equiv.swap 0 1)]
    · have hI : I = (I ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 := by funext x; simp
      rw [toMatrix_swap, toMatrix_tensorOp, ite_eq_left hI]
      simp [Fin.prod_univ_two]
    · intro J _ hJ
      rw [toMatrix_swap, ite_eq_right, zero_mul]
      intro h
      apply hJ
      funext x
      have hx := congrFun h (Equiv.swap 0 1 x)
      simpa using hx.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun I _ => hinner I]
  have h := Fintype.sum_equiv (finTwoArrowEquiv (Fin d))
    (fun I : Fin 2 → Fin d => f 0 (I 1) (I 0) * f 1 (I 0) (I 1))
    (fun p : Fin d × Fin d => f 0 p.2 p.1 * f 1 p.1 p.2) (fun I => rfl)
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]

/-- `Tr(A ⊗ B) = Tr A · Tr B`. -/
theorem trace_tensorOp_two (f : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.trace ℂ (TensV d 2) (tensorOp f) = (f 0).trace * (f 1).trace := by
  rw [trace_tensorOp, Fin.prod_univ_two]

/-! ### Tensor powers of an endomorphism of `ℂ^d` -/

/-- The tensor power `g^{⊗k}` of an endomorphism is the tensor power of its matrix. -/
theorem diagAction_eq_tensorPow_toMatrix' (g : Module.End ℂ (Fin d → ℂ)) :
    diagAction d k g = tensorPow d k (LinearMap.toMatrix' g) := by
  rw [← diagAction_eq_tensorPow, Matrix.toLin'_toMatrix']

/-- The trace is the sum of the diagonal matrix entries. -/
theorem trace_eq_sum_diag (g : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.trace ℂ (Fin d → ℂ) g = ∑ i, LinearMap.toMatrix' g i i :=
  LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)) g

/-- The trace of an endomorphism is the trace of its matrix. -/
theorem trace_toMatrix' (g : Module.End ℂ (Fin d → ℂ)) :
    (LinearMap.toMatrix' g).trace = LinearMap.trace ℂ (Fin d → ℂ) g :=
  (trace_eq_sum_diag g).symm

/-- The trace of a tensor power is the power of the trace: `Tr(g^{⊗k}) = Tr(g)^k`. -/
theorem trace_diagAction (g : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.trace ℂ (TensV d k) (diagAction d k g)
      = LinearMap.trace ℂ (Fin d → ℂ) g ^ k := by
  rw [diagAction_eq_tensorPow_toMatrix', tensorPow, trace_tensorOp, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, trace_toMatrix']

/-- Contracting a twofold tensor power with the swap operator squares the operator:
`Tr(𝔽 g^{⊗2}) = Tr(g ∘ g)`. -/
theorem trace_swap_comp_diagAction (g : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.trace ℂ (TensV d 2) (𝔽 d ∘ₗ diagAction d 2 g)
      = LinearMap.trace ℂ (Fin d → ℂ) (g ∘ₗ g) := by
  rw [diagAction_eq_tensorPow_toMatrix', tensorPow, trace_swap_comp_tensorOp,
    ← LinearMap.toMatrix'_comp, trace_toMatrix']

/-! ### Traces of compositions, in matrix entries -/

/-- The trace of a product on `ℂ^d`, in matrix entries: `Tr(ρ S) = ∑_{a,c} ρ_{ac} S_{ca}`. -/
theorem trace_comp_eq_sum (ρ S : Module.End ℂ (Fin d → ℂ)) :
    LinearMap.trace ℂ (Fin d → ℂ) (ρ ∘ₗ S)
      = ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 * LinearMap.toMatrix' S p.2 p.1 := by
  rw [trace_eq_sum_diag, LinearMap.toMatrix'_comp]
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- The Born-weighted snapshot `Tr(ρ S) · S` is the contraction of `S^{⊗2}` against `ρ` in the
first tensor factor; this is the pointwise form of the partial-trace step of Observation 58. -/
theorem trace_comp_mul_toMatrix' (ρ S : Module.End ℂ (Fin d → ℂ)) (i j : Fin d) :
    LinearMap.trace ℂ (Fin d → ℂ) (ρ ∘ₗ S) * LinearMap.toMatrix' S i j =
      ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
        LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (diagAction d 2 S) ![p.2, i] ![p.1, j] := by
  rw [trace_comp_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [toMatrix_diagAction]
  simp [Fin.prod_univ_two, mul_assoc]

/-- Entrywise form of `Tr₁((ρ ⊗ I) · (a I + b 𝔽)) = a Tr(ρ) I + b ρ`.
The identity and swap coefficients are independent; no Haar moment formula is used. -/
theorem contract_smul_id_add_smul_swap (a b : ℂ)
    (ρ : Module.End ℂ (Fin d → ℂ)) (i j : Fin d) :
    ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
        LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (a • (LinearMap.id : Module.End ℂ (TensV d 2)) + b • 𝔽 d)
          ![p.2, i] ![p.1, j] =
      a * LinearMap.trace ℂ (Fin d → ℂ) ρ * (if i = j then 1 else 0) +
        b * LinearMap.toMatrix' ρ i j := by
  have h_id : ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
      LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (LinearMap.id : Module.End ℂ (TensV d 2)) ![p.2, i] ![p.1, j] =
      LinearMap.trace ℂ (Fin d → ℂ) ρ * (if i = j then 1 else 0) := by
    rw [trace_eq_sum_diag]
    by_cases h : i = j <;> simp [Matrix.one_apply, Fintype.sum_prod_type,
      funext_iff, Fin.forall_fin_two, h, eq_comm]
  have h_swap : ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
      LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (𝔽 d) ![p.2, i] ![p.1, j] = LinearMap.toMatrix' ρ i j := by
    simp [toMatrix_swap, Fintype.sum_prod_type, funext_iff, Fin.forall_fin_two,
      and_comm, ite_and]
  simp only [_root_.map_smul, _root_.map_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  calc _ = a *
        (∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
          LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (LinearMap.id : Module.End ℂ (TensV d 2)) ![p.2, i] ![p.1, j]) +
        b * ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
          LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (𝔽 d) ![p.2, i] ![p.1, j] := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by rw [h_id, h_swap, mul_assoc]

end SchurWeyl

end
