/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import QuantumInfo.Measurements.POVM

/-!
# Unitary-basis measurements

Local extensions intended for contribution to Physlib. The `POVM` type and its
`measure` probabilities already come from Physlib; this module adds measurement in
a unitary-rotated computational basis, the continuity of its effects in the unitary,
and the trace formula for those probabilities.

These extensions depend only on Physlib and are not yet upstream. LeanHaar-specific
snapshot conversions and Haar averaging belong in the classical-shadow application.
-/

noncomputable section
open scoped BigOperators ComplexOrder RealInnerProductSpace

namespace POVM

/-- The computational-basis measurement after applying the unitary `U`.
Its effects are `U† |b⟩⟨b| U`. -/
def unitaryBasis {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) : POVM d d where
  mats b := (MState.pure (Ket.basis b)).M.conj (star U : Matrix d d ℂ)
  nonneg b := HermitianMat.conj_nonneg _ (MState.pure (Ket.basis b)).nonneg
  normalized := by
    rw [← map_sum]
    have hsum : ∑ b : d, (MState.pure (Ket.basis b)).M = 1 := by
      apply HermitianMat.ext
      simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_one, MState.mat_M]
      ext i j
      simp [Matrix.sum_apply, MState.pure_apply, Ket.basis, Ket.apply, Matrix.one_apply, eq_comm]
    rw [hsum]
    exact HermitianMat.conj_one_unitary (star U)

/-- The matrix of a rotated-basis effect is `U† |b⟩⟨b| U`. -/
@[simp] theorem unitaryBasis_mats_mat {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (b : d) :
    ((unitaryBasis U).mats b).mat =
      star (U : Matrix d d ℂ) * Matrix.single b b 1 * (U : Matrix d d ℂ) := by
  have hp : (MState.pure (Ket.basis b)).m = Matrix.single b b 1 := by
    ext i j
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [MState.pure_apply, Ket.basis, Ket.apply, Matrix.single, hbi, hbj]
  simp only [unitaryBasis, HermitianMat.conj_apply_mat, MState.mat_M, hp,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- The effects of the rotated-basis measurement depend continuously on the unitary. -/
theorem continuous_unitaryBasis_mats {d : Type*} [Fintype d] [DecidableEq d] (b : d) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ => (unitaryBasis U).mats b) := by
  unfold unitaryBasis
  apply (HermitianMat.continuous_conj _).comp
  fun_prop

/-- A POVM's outcome probability is the Born trace coefficient. -/
theorem measure_eq_trace {ι d : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] (E : POVM ι d) (ρ : MState d) (x : ι) :
    (((E.measure ρ) x : ℝ) : ℂ) = Matrix.trace (ρ.m * (E.mats x).mat) := by
  change ((⟪E.mats x, ρ.M⟫ : ℝ) : ℂ) = _
  calc
    _ = ((E.mats x).mat * ρ.M.mat).trace := HermitianMat.inner_eq_trace_rc _ _
    _ = _ := Matrix.trace_mul_comm _ _

end POVM
