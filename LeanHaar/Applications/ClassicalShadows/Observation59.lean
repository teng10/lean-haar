/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moments.k2Moment
import LeanHaar.ForPhyslib.POVM
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Observation 59: the Haar-averaged snapshot and shadow reconstruction

The classical-shadow protocol on `ℂ^d` draws a Haar-random unitary `U`, measures in the
rotated basis and records the snapshot `U† |b⟩⟨b| U` of the outcome `b`. For a state `ρ` the
expected snapshot is `𝔼_U ∑_b p(b | U, ρ) U† |b⟩⟨b| U`, with Born probabilities
`p(b | U, ρ) = Tr(ρ U† |b⟩⟨b| U)`. The project's **Observation 59** evaluates it as
`(I + ρ)/(d + 1)`, so the sample `(d + 1) U† |b⟩⟨b| U - I` has expectation `ρ`.

`POVM.unitaryBasis` supplies the snapshots and their Born probabilities. This file
specializes `k2_moment` to the computational-basis projectors and evaluates the average for
`d ≥ 2`. It then defines the `haarShadow` estimator, and the final corollary
`haarShadow_unbiased` combines the calculation with Physlib Born-probability normalization
to recover the input state in expectation.

For the protocol, see Huang, Kueng, and Preskill, *Predicting Many Properties of a Quantum
System from Very Few Measurements*, *Nature Physics* 16, 1050–1057 (2020)
([arXiv:2002.08953](https://arxiv.org/abs/2002.08953)).
The observation numbers are the project's labels.

## Main definitions

* `ClassicalShadows.haarShadow`: the reconstructed sample `(d + 1) U† |b⟩⟨b| U - I`.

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
recorded snapshot are the two tensor factors of the second moment `SchurWeyl.momentChannel`.
The trace-weighted entry is a scalar linear functional of that moment. Its entry formula
holds for an arbitrary matrix in place of `ρ` and is kept as a private lemma.
-/

noncomputable section

namespace ClassicalShadows

open SchurWeyl MeasureTheory Measure

variable {d : ℕ}

/-! ### Specializing the second Haar moment -/

/-- Specialize `k2_moment` to each computational-basis projector's tensor square and sum
across the `d` basis outcomes. Each projector has trace one and is idempotent, so both
trace contractions equal one. The result is `∑ᵦ 𝔼[(U†PᵦU)⊗(U†PᵦU)] = (I + 𝔽)/(d + 1)`.
This sum contains no Born weights; the expectation uses the core Haar moment channel. -/
theorem unitarySnapshotMoment_two (d : ℕ) [Fact (2 ≤ d)] :
    (∑ b : Fin d, momentChannel 2 (haarProb d)
      (Matrix.piProd fun _ : Fin 2 => Matrix.single b b (1 : ℂ))) =
      ((d : ℂ) + 1)⁻¹ • ((1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) + 𝔽 d) := by
  let : NeZero d := ⟨by have := Fact.out (p := 2 ≤ d); omega⟩
  have hd : (d : ℂ) ≠ 0 := NeZero.natCast_ne d ℂ
  have hdm1 : (d : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr <| by exact_mod_cast Nat.ne_of_gt (Fact.out (p := 2 ≤ d))
  have hdp1 : (d : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero d
  have hd2m1 : (d : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (d : ℂ) ^ 2 - 1 = ((d : ℂ) - 1) * ((d : ℂ) + 1) by ring]
    exact mul_ne_zero hdm1 hdp1
  have hcoeff : (d : ℂ) * ((1 - (d : ℂ)⁻¹) / ((d : ℂ) ^ 2 - 1)) = ((d : ℂ) + 1)⁻¹ := by
    field_simp
    ring
  have htrace (b : Fin d) : (Matrix.piProd fun _ : Fin 2 => Matrix.single b b (1 : ℂ)).trace = 1 := by
    rw [Matrix.trace_piProd]
    simp
  have hswap (b : Fin d) :
      (𝔽 d * Matrix.piProd (fun _ : Fin 2 => Matrix.single b b (1 : ℂ))).trace = 1 := by
    rw [trace_swap_mul_piProd]
    simp [Matrix.single_mul_single_same]
  simp_rw [k2_moment, htrace, hswap]
  simp only [mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, hcoeff,
    smul_add]

/-! ### The Haar-averaged snapshot -/

/-- The Born-weighted entry is the first-factor contraction of the summed second moment:
`∑ᵦ 𝔼[Tr(ρ Sᵦ) Sᵦᵢⱼ] = ∑ₐᶜ ρₐᶜ (∑ᵦ 𝔼[Sᵦ⊗Sᵦ])[(c,i),(a,j)]`. -/
private theorem sum_integral_bornWeighted_snapshot (ρ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∑ b : Fin d, ∫ U, (ρ * ((POVM.unitaryBasis U).mats b).mat).trace *
        ((POVM.unitaryBasis U).mats b).mat i j ∂(haarProb d) =
      ∑ p : Fin d × Fin d, ρ p.1 p.2 *
        (∑ b : Fin d, momentChannel 2 (haarProb d)
          (Matrix.piProd fun _ : Fin 2 => Matrix.single b b (1 : ℂ))) ![p.2, i] ![p.1, j] := by
  let L : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ →ₗ[ℂ] ℂ :=
    { toFun X := ∑ p : Fin d × Fin d, ρ p.1 p.2 * X ![p.2, i] ![p.1, j]
      map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
      map_smul' c X := by simp [Finset.mul_sum, mul_left_comm] }
  have hL_apply (X : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
      L X = ∑ p : Fin d × Fin d, ρ p.1 p.2 * X ![p.2, i] ![p.1, j] := rfl
  have hL (S : Matrix (Fin d) (Fin d) ℂ) :
      L (Matrix.piProd fun _ : Fin 2 => S) = (ρ * S).trace * S i j := by
    rw [hL_apply]
    simp [Matrix.piProd, Fin.prod_univ_two, Matrix.trace, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]
  calc
    _ = ∑ b : Fin d, L (momentChannel 2 (haarProb d)
        (Matrix.piProd fun _ : Fin 2 => Matrix.single b b (1 : ℂ))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [linearMap_momentChannel]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change (ρ * ((POVM.unitaryBasis U).mats b).mat).trace *
        ((POVM.unitaryBasis U).mats b).mat i j =
        L ((Matrix.piProd fun _ : Fin 2 => star (U : Matrix (Fin d) (Fin d) ℂ)) *
          (Matrix.piProd fun _ : Fin 2 => Matrix.single b b (1 : ℂ)) *
          (Matrix.piProd fun _ : Fin 2 => (U : Matrix (Fin d) (Fin d) ℂ)))
      rw [← Matrix.piProd_mul, ← Matrix.piProd_mul, ← POVM.unitaryBasis_mats_mat]
      exact (hL _).symm
    _ = _ := by
      rw [← _root_.map_sum, hL_apply]

/-- Entry form of Observation 59 for an arbitrary matrix `ρ`:
`∑ᵦ 𝔼[Tr(ρ Sᵦ) Sᵦ] = (Tr(ρ) I + ρ)/(d + 1)`. -/
private theorem sum_integral_bornWeighted_snapshot_eq [Fact (2 ≤ d)]
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∑ b : Fin d, ∫ U, (ρ * ((POVM.unitaryBasis U).mats b).mat).trace *
        ((POVM.unitaryBasis U).mats b).mat i j ∂(haarProb d) =
      ((d : ℂ) + 1)⁻¹ * (ρ.trace * (1 : Matrix (Fin d) (Fin d) ℂ) i j + ρ i j) := by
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
  apply HermitianMat.ext
  ext i j
  rw [mat_integral_apply (continuous_bornWeighted_snapshots ρ)]
  simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, Matrix.sum_apply,
    Matrix.smul_apply]
  rw [integral_finsetSum]
  · have he := sum_integral_bornWeighted_snapshot_eq ρ.m i j
    simp_rw [← POVM.measure_eq_trace] at he
    rw [ρ.tr', one_mul] at he
    simpa only [HermitianMat.mat_smul,
      HermitianMat.mat_add, HermitianMat.mat_one, Matrix.smul_apply, Matrix.add_apply,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, MState.mat_M] using he
  · intro b _
    exact integrable_haarProb_of_continuous
      ((continuous_apply_apply i j).comp
        (HermitianMat.continuous_mat.comp (continuous_bornWeighted_snapshot ρ b)))

/-- The reconstructed snapshot `(d + 1) U†|b⟩⟨b|U - I` for a global Haar basis measurement,
where `U†|b⟩⟨b|U` is the POVM effect `(POVM.unitaryBasis U).mats b`. The setting and observed
outcome determine the estimate; the unknown state does not. It need not be positive. -/
def haarShadow (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) : HermitianMat (Fin d) ℂ :=
  ((d : ℝ) + 1) • (POVM.unitaryBasis U).mats b - 1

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
