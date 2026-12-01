/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moments.k2Moment
import LeanHaar.Applications.ClassicalShadows.UnitarySnapshots
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Observation 59: the Haar-averaged snapshot and shadow reconstruction

The classical-shadow protocol on `ℂ^d` draws a Haar-random unitary `U`, measures in the
rotated basis and records the snapshot `U† |b⟩⟨b| U` of the outcome `b`. For a state `ρ` the
expected snapshot is `𝔼_U ∑_b p(b | U, ρ) U† |b⟩⟨b| U`, with Born probabilities
`p(b | U, ρ) = Tr(ρ U† |b⟩⟨b| U)`. The project's **Observation 59** evaluates it as
`(I + ρ)/(d + 1)`, so the sample `(d + 1) U† |b⟩⟨b| U - I` has expectation `ρ`.

The snapshots and the `haarShadow` estimator are defined in `UnitarySnapshots`. This file
specializes `k2_moment` to the computational-basis projectors and evaluates the average for
`d ≥ 2`. The final corollary `haarShadow_unbiased` combines that calculation with Physlib
Born-probability normalization to recover the input state in expectation.

For the protocol, see Huang, Kueng, and Preskill, *Predicting Many Properties of a Quantum
System from Very Few Measurements*, *Nature Physics* 16, 1050–1057 (2020)
([arXiv:2002.08953](https://arxiv.org/abs/2002.08953)).
The observation numbers are the project's labels.

## Main results

* `ClassicalShadows.unitarySnapshotMoment_two`: the summed second snapshot moment, obtained
  from `k2_moment`.
* `ClassicalShadows.integral_bornWeighted_snapshots`: the expected snapshot is
  `(I + ρ)/(d + 1)`.
* `ClassicalShadows.haarShadow_unbiased`: the Born-weighted Haar expectation of the
  reconstructed sample equals the input density state.

## Implementation notes

The two results about states are `HermitianMat`-valued Bochner integrals in Physlib's types.
Their proof works entrywise in the computational basis, where the Born weight and the
recorded snapshot are the two tensor factors of the second moment `SchurWeyl.momentOp`.
Working entrywise avoids a norm on `End(ℂ^d)`. The entry formula holds for an arbitrary
operator in place of `ρ` and is kept as a private lemma.
-/

noncomputable section

namespace ClassicalShadows

open SchurWeyl MeasureTheory Measure

variable {d : ℕ}

/-! ### Specializing the second Haar moment -/

/-- Specialize `k2_moment` to each computational-basis projector's tensor square and sum
across the `d` basis outcomes. Each projector has trace one and is idempotent, so the identity
and swap trace contractions are both one. The resulting unnormalized sum is
`(I + 𝔽)/(d + 1)`. This is a corollary of the existing second Haar moment formula.
The sum contains no Born weights. `diagAction_unitarySnapshot` identifies each
projector-orbit moment directly with the corresponding physical snapshot moment. -/
theorem unitarySnapshotMoment_two (d : ℕ) [Fact (2 ≤ d)] :
    (∑ b : Fin d, momentOp (diagAction d 2 (unitarySnapshot 1 b))) =
      ((d : ℂ) + 1)⁻¹ • ((LinearMap.id : Module.End ℂ (TensV d 2)) + 𝔽 d) := by
  let : NeZero d := ⟨by have := Fact.out (p := 2 ≤ d); omega⟩
  have hd : (d : ℂ) ≠ 0 := NeZero.natCast_ne d ℂ
  have hdm1 : (d : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr <| by exact_mod_cast Nat.ne_of_gt (Fact.out (p := 2 ≤ d))
  have hdp1 : (d : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero d
  have hd2m1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) by ring]
    exact mul_ne_zero hdm1 hdp1
  -- every summand has the same two trace contractions, both equal to `1`
  have hcoeff : (d : ℂ) * ((1 - (d : ℂ)⁻¹) / ((d : ℂ) ^ 2 - 1)) = ((d : ℂ) + 1)⁻¹ := by
    field_simp
    ring
  simp_rw [k2_moment]
  simp only [smul_eq_mul, Module.End.mul_eq_comp, trace_diagAction, trace_swap_comp_diagAction,
    unitarySnapshot_one_comp_self, trace_unitarySnapshot_one, one_pow, mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, hcoeff,
    smul_add]

/-! ### The Haar-averaged snapshot -/

/-- The entrywise Born-weighted snapshot average is the contraction against `ρ` of the
summed projector-orbit moment `∑_b 𝔼_U[(U†|b⟩⟨b|U)^{⊗2}]`. The snapshot orbit
uses the same Heisenberg action as the core moment operator. -/
private theorem sum_integral_bornWeighted_snapshot (ρ : Module.End ℂ (Fin d → ℂ)) (i j : Fin d) :
    ∑ b : Fin d, ∫ U, LinearMap.trace ℂ (Fin d → ℂ) (ρ ∘ₗ unitarySnapshot U b) *
        LinearMap.toMatrix' (unitarySnapshot U b) i j ∂(haarProb d)
      = ∑ p : Fin d × Fin d, LinearMap.toMatrix' ρ p.1 p.2 *
          LinearMap.toMatrix (tensorBasis d 2) (tensorBasis d 2) (∑ b : Fin d, momentOp (diagAction d 2 (unitarySnapshot 1 b)))
            ![p.2, i] ![p.1, j] := by
  simp_rw [_root_.map_sum, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [trace_comp_mul_toMatrix']
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [MeasureTheory.integral_const_mul, toMatrix_momentOp]
    simp only [momentMatrix, ← diagAction_unitarySnapshot]
  · intro p _
    simpa only [← diagAction_unitarySnapshot] using
      (integrable_actOn_entry
        (diagAction d 2 (unitarySnapshot 1 b)) ![p.2, i] ![p.1, j]).const_mul
          (LinearMap.toMatrix' ρ p.1 p.2)

/-- Entry form of Observation 59 for an arbitrary operator `ρ`:
`∑_b 𝔼_U[Tr(ρ S_{U,b}) S_{U,b}] = (Tr(ρ) I + ρ)/(d + 1)`. -/
private theorem sum_integral_bornWeighted_snapshot_eq [Fact (2 ≤ d)]
    (ρ : Module.End ℂ (Fin d → ℂ)) (i j : Fin d) :
    ∑ b : Fin d, ∫ U, LinearMap.trace ℂ (Fin d → ℂ) (ρ ∘ₗ unitarySnapshot U b) *
        LinearMap.toMatrix' (unitarySnapshot U b) i j ∂(haarProb d) =
      ((d : ℂ) + 1)⁻¹ * (LinearMap.trace ℂ (Fin d → ℂ) ρ * (1 : Matrix (Fin d) (Fin d) ℂ) i j +
        LinearMap.toMatrix' ρ i j) := by
  -- Write the average as a contraction of the second moment, then evaluate it.
  rw [sum_integral_bornWeighted_snapshot, unitarySnapshotMoment_two, smul_add,
    contract_smul_id_add_smul_swap]
  simp [Matrix.one_apply, mul_add]

/-! ### Born-weighted Haar reconstruction -/

private lemma continuous_bornWeighted_snapshot (ρ : MState (Fin d)) (b : Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ((POVM.unitaryBasis U).measure ρ b : ℝ) • (POVM.unitaryBasis U).mats b) :=
  ((POVM.continuous_unitaryBasis_mats b).inner (𝕜 := ℝ) continuous_const).smul
    (POVM.continuous_unitaryBasis_mats b)

private lemma continuous_bornWeighted_snapshots (ρ : MState (Fin d)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ∑ b, ((POVM.unitaryBasis U).measure ρ b : ℝ) • (POVM.unitaryBasis U).mats b) :=
  continuous_finsetSum _ fun b _ => continuous_bornWeighted_snapshot ρ b

open scoped Matrix.Norms.Elementwise in
/-- Entries of the Haar average of a continuous `HermitianMat`-valued function are the Haar
averages of its entries. Stated with `Continuous`, so no `ContinuousENorm` instance on
`HermitianMat` has to be synthesized. -/
private lemma mat_integral_apply {f : Matrix.unitaryGroup (Fin d) ℂ → HermitianMat (Fin d) ℂ}
    (hf : Continuous f) (i j : Fin d) :
    (∫ U, f U ∂haarProb d).mat i j = ∫ U, (f U).mat i j ∂haarProb d := by
  have hmat : (∫ U, f U ∂haarProb d).mat = ∫ U, (f U).mat ∂haarProb d :=
    ((HermitianMat.matₗ (R := ℝ)).integral_comp_comm
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  have hmat_int := (HermitianMat.matₗ (n := Fin d) (α := ℂ) (R := ℝ)).integrable_comp
    (μ := haarProb d)
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hmat]
  exact (congrFun (eval_integral hmat_int.eval i) j).trans
    (eval_integral (hmat_int.eval i).eval j)

/-- **Observation 59.** The expected snapshot of the Haar-random classical-shadow protocol
is `(I + ρ)/(d + 1)`. The integral samples the basis with `haarProb`; the inner sum weights
each recorded snapshot by its Born probability. -/
theorem integral_bornWeighted_snapshots [Fact (2 ≤ d)] (ρ : MState (Fin d)) :
    (∫ U, (∑ b, ((POVM.unitaryBasis U).measure ρ b : ℝ) •
      (POVM.unitaryBasis U).mats b) ∂haarProb d) =
      ((d : ℝ) + 1)⁻¹ • (1 + ρ.M) := by
  have ht : LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' ρ.m) = 1 := by
    rw [← trace_toMatrix', LinearMap.toMatrix'_toLin']
    exact ρ.tr'
  apply HermitianMat.ext
  ext i j
  rw [mat_integral_apply (continuous_bornWeighted_snapshots ρ)]
  simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Matrix.sum_apply,
    Matrix.smul_apply]
  rw [integral_finsetSum]
  · have he := sum_integral_bornWeighted_snapshot_eq (Matrix.toLin' ρ.m) i j
    simp_rw [← measure_unitaryBasis] at he
    rw [ht, one_mul, LinearMap.toMatrix'_toLin'] at he
    simpa only [← toMatrix'_unitarySnapshot, HermitianMat.mat_smul,
      HermitianMat.mat_add, HermitianMat.mat_one, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, MState.mat_M] using he
  · intro b _
    exact integrable_haarProb_of_continuous
      ((continuous_apply_apply i j).comp
        (HermitianMat.continuous_mat.comp (continuous_bornWeighted_snapshot ρ b)))

/-- The Born-weighted expectation of the Haar shadow equals the unknown input state.
The integral samples the basis with `haarProb`; the inner sum samples its Born outcome. -/
lemma haarShadow_unbiased [Fact (2 ≤ d)] (ρ : MState (Fin d)) :
    (∫ U, (∑ b, ((POVM.unitaryBasis U).measure ρ b : ℝ) • haarShadow U b)
      ∂haarProb d) = ρ.M := by
  have hsum (U : Matrix.unitaryGroup (Fin d) ℂ) :
      ∑ b, ((POVM.unitaryBasis U).measure ρ b : ℝ) • haarShadow U b =
        ((d : ℝ) + 1) • (∑ b, ((POVM.unitaryBasis U).measure ρ b : ℝ) •
          (POVM.unitaryBasis U).mats b) - 1 := by
    simp only [haarShadow, smul_sub, smul_comm _ ((d : ℝ) + 1),
      Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.sum_smul,
      ProbDistribution.normalized, one_smul]
  simp_rw [hsum]
  rw [integral_sub]
  · rw [integral_smul, integral_bornWeighted_snapshots, integral_const]
    simp only [probReal_univ, one_smul, smul_smul,
      mul_inv_cancel₀ (by positivity : (d : ℝ) + 1 ≠ 0)]
    abel
  · exact ((continuous_bornWeighted_snapshots ρ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul ((d : ℝ) + 1)
  · exact integrable_const _

end ClassicalShadows
