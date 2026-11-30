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
  mats b := HermitianMat.conj ((U : Matrix d d ℂ).conjTranspose)
    ⟨Matrix.single b b 1, by
      change (Matrix.single b b (1 : ℂ)).IsHermitian
      simp [Matrix.IsHermitian]⟩
  nonneg b := HermitianMat.conj_nonneg _ (HermitianMat.zero_le_iff.mpr
    ((Matrix.PosSemidef.stdBasisMatrix_iff_eq b b (zero_lt_one' ℂ)).2 rfl))
  normalized := by
    apply HermitianMat.ext
    simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_one]
    change ∑ i, (U : Matrix d d ℂ).conjTranspose * Matrix.single i i 1 *
      (U : Matrix d d ℂ).conjTranspose.conjTranspose = 1
    rw [Matrix.conjTranspose_conjTranspose, ← Finset.sum_mul, ← Finset.mul_sum,
      Matrix.sum_single_one, Matrix.mul_one]
    exact U.prop.1

/-- The matrix of a rotated-basis effect is `U† |b⟩⟨b| U`. -/
@[simp] theorem unitaryBasis_mats_mat {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (b : d) :
    ((unitaryBasis U).mats b).mat =
      star (U : Matrix d d ℂ) * Matrix.single b b 1 * (U : Matrix d d ℂ) := by
  simp [unitaryBasis, Matrix.star_eq_conjTranspose]
  exact (HermitianMat.conj_apply_mat _ _).trans (by simp)

/-- The effects of the rotated-basis measurement depend continuously on the unitary. -/
theorem continuous_unitaryBasis_mats {d : Type*} [Fintype d] [DecidableEq d] (b : d) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ => (unitaryBasis U).mats b) := by
  unfold unitaryBasis
  apply (HermitianMat.continuous_conj _).comp
  fun_prop

/-- A POVM's outcome probability is the Born trace coefficient. -/
theorem measure_eq_trace {X d : Type*} [Fintype d] [DecidableEq d]
    [Fintype X] (E : POVM X d) (ρ : MState d) (x : X) :
    (((E.measure ρ) x : ℝ) : ℂ) = Matrix.trace (ρ.m * (E.mats x).mat) := by
  change ((⟪E.mats x, ρ.M⟫ : ℝ) : ℂ) = _
  calc
    _ = ((E.mats x).mat * ρ.M.mat).trace := HermitianMat.inner_eq_trace_rc _ _
    _ = _ := Matrix.trace_mul_comm _ _

end POVM
