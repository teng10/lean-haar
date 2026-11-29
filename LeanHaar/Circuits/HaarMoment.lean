/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.WeingartenInverse
import LeanHaar.SupportingDocs.HaarInvariance
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Vectorized unitary conjugation and Haar integration

`vecActOn` is the continuous monoid homomorphism representing tensor-power
conjugation on Euclidean operator coordinates. `vecActOn_endVec` identifies it
with the core action `actOn`; its Haar integral therefore computes `momentOp`.
Multiplication is composition, so `B * A` applies `A` first.

Local and global averages use ordinary integral notation. The final theorem
expresses the global Haar integral as a Weingarten sum in the stable range.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Kronecker

namespace SchurWeyl

variable {d k : ℕ}

private theorem matrix_action_endVec (U : Matrix.unitaryGroup (Fin d) ℂ)
    (X : Module.End ℂ (TensV d k)) :
    (Matrix.toEuclideanLin (fun p q =>
      (∏ c, U (p.1 c) (q.1 c)) * star (∏ c, U (p.2 c) (q.2 c)))).toContinuousLinearMap
        (endVec X) = endVec (actOn X U) := by
  let A : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
    fun I J => ∏ c, (U : Matrix (Fin d) (Fin d) ℂ) (I c) (J c)
  have hU : toEndMatrix d k (diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ))) = A := by
    ext I J
    simp only [toEndMatrix_diagAction, LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin', A]
  have hstar : (toEndMatrix d k (diagAction d k
      (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))))).transpose = A.map star := by
    ext I J
    simp only [Matrix.transpose_apply, toEndMatrix_diagAction,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.star_apply,
      Matrix.map_apply, A, star_prod]
  -- Mathlib vectorizes by (column, row), while endVec uses (row, column).
  apply (WithLp.equiv 2 _).injective
  change (A ⊗ₖ A.map star) *ᵥ (toEndMatrix d k X).transpose.vec =
    (toEndMatrix d k (actOn X U)).transpose.vec
  rw [Matrix.kronecker_mulVec_vec, actOn, toEndMatrix_comp, toEndMatrix_comp]
  simp only [Matrix.transpose_mul, hU, hstar, Matrix.mul_assoc]

/-- Tensor-power conjugation on vectorized operators, with its composition and
continuity laws. The Euclidean inner product is the Hilbert–Schmidt inner product. -/
def vecActOn : Matrix.unitaryGroup (Fin d) ℂ →ₜ*
    (EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d))) := by
  let raw (U : Matrix.unitaryGroup (Fin d) ℂ) :=
    (Matrix.toEuclideanLin (fun p q : (Fin k → Fin d) × (Fin k → Fin d) =>
      (∏ c, U (p.1 c) (q.1 c)) * star (∏ c, U (p.2 c) (q.2 c)))).toContinuousLinearMap
  have heval (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Module.End ℂ (TensV d k)) :
      raw U (endVec X) = endVec (actOn X U) := matrix_action_endVec U X
  refine { toFun := raw, map_one' := ?_, map_mul' := ?_, continuous_toFun := ?_ }
  · apply ContinuousLinearMap.ext
    intro x
    obtain ⟨X, rfl⟩ := endVec.surjective x
    rw [heval]
    have hid : diagAction d k LinearMap.id = LinearMap.id := map_one (diagAction d k)
    simp [actOn, Matrix.toLin'_one, hid]
  · intro U V
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨X, rfl⟩ := endVec.surjective x
    rw [ContinuousLinearMap.mul_apply, heval, heval, heval]
    exact congrArg endVec (conj_actOn X U V).symm
  · refine continuous_clm_apply.mpr ?_
    intro x
    obtain ⟨X, hx⟩ := (endVec (d := d) (k := k)).surjective x
    have hentries : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        WithLp.toLp 2 (fun p : (Fin k → Fin d) × (Fin k → Fin d) =>
          toEndMatrix d k (actOn X U) p.1 p.2)) :=
      (PiLp.continuous_toLp 2 (fun _ : (Fin k → Fin d) × (Fin k → Fin d) => ℂ)).comp
        (continuous_pi fun p => continuous_actOn_entry X p.1 p.2)
    apply hentries.congr
    intro U
    rw [← hx, heval]
    rfl

private theorem vecActOn_matrix (U : Matrix.unitaryGroup (Fin d) ℂ) :
    vecActOn (k := k) U =
      (Matrix.toEuclideanLin (fun p q =>
        (∏ c, U (p.1 c) (q.1 c)) * star (∏ c, U (p.2 c) (q.2 c)))).toContinuousLinearMap := rfl

/-- Vectorized conjugation is exactly the existing tensor-power conjugation. -/
theorem vecActOn_endVec (U : Matrix.unitaryGroup (Fin d) ℂ)
    (X : Module.End ℂ (TensV d k)) :
    vecActOn U (endVec X) = endVec (actOn X U) := matrix_action_endVec U X

/-- Matrix entries of the vectorized conjugation operator. -/
theorem vecActOn_single_apply (U : Matrix.unitaryGroup (Fin d) ℂ)
    (p r : (Fin k → Fin d) × (Fin k → Fin d)) :
    vecActOn (k := k) U (EuclideanSpace.single r 1) p =
      (∏ c, U (p.1 c) (r.1 c)) * star (∏ c, U (p.2 c) (r.2 c)) := by
  simp [vecActOn_matrix, Matrix.toLpLin_apply]

/-- Adjoint conjugation is conjugation by the inverse unitary. -/
@[simp] theorem vecActOn_adjoint (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (vecActOn (k := k) U).adjoint = vecActOn (k := k) (star U) := by
  simp only [vecActOn_matrix]
  rw [← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 2
  ext p q
  simp only [_root_.Unitary.coe_star, Matrix.star_apply, Matrix.conjTranspose_apply,
    star_mul, star_star, star_prod]
  ring

/-- The adjoint of an averaged conjugation averages the inverse conjugations. -/
theorem adjoint_integral_vecActOn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {L : α → Matrix.unitaryGroup (Fin d) ℂ}
    (hi : Integrable (fun a => vecActOn (k := k) (L a)) μ) :
    (∫ a, vecActOn (k := k) (L a) ∂μ).adjoint =
      ∫ a, vecActOn (k := k) (star (L a)) ∂μ := by
  let A := (ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)))
    (F := EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)))).toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have h := ContinuousLinearMap.integral_comp_commSL (by simp) A hi
  change (∫ a, (vecActOn (k := k) (L a)).adjoint ∂μ) =
    (∫ a, vecActOn (k := k) (L a) ∂μ).adjoint at h
  rw [← h]
  simp_rw [vecActOn_adjoint]

/-- A continuous operator-valued function on the compact unitary group is integrable. -/
theorem integrable_vecActOn : Integrable (vecActOn (d := d) (k := k)) (haarProb d) :=
  vecActOn.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Averaging vectorized conjugation computes the existing Haar moment operator. -/
theorem integral_vecActOn_endVec (X : Module.End ℂ (TensV d k)) :
    (∫ U, vecActOn U ∂haarProb d) (endVec X) = endVec (momentOp X) := by
  ext p
  rw [ContinuousLinearMap.integral_apply integrable_vecActOn,
    eval_integral_piLp (fun i => (integrable_vecActOn.apply_continuousLinearMap _).eval_piLp i)]
  simp only [vecActOn_endVec]
  change (∫ U, toEndMatrix d k (actOn X U) p.1 p.2 ∂haarProb d) =
    toEndMatrix d k (momentOp X) p.1 p.2
  rw [toEndMatrix_momentOp]
  rfl

/-- The conjugations represented by a continuous placement are Haar integrable. -/
private theorem integrable_vecActOn_comp {D : ℕ}
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    Integrable (fun U => vecActOn (k := k) (J U)) (haarProb d) :=
  (vecActOn.continuous.comp J.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Averaging conjugation along any continuous placement gives a self-adjoint operator. -/
theorem integral_vecActOn_comp_adjoint {D : ℕ}
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    (∫ U, vecActOn (k := k) (J U) ∂haarProb d).adjoint =
      ∫ U, vecActOn (k := k) (J U) ∂haarProb d := by
  rw [adjoint_integral_vecActOn (integrable_vecActOn_comp J)]
  have hs (U : Matrix.unitaryGroup (Fin d) ℂ) : star (J U) = J (U⁻¹) := by
    rw [Unitary.star_eq_inv, map_inv]
  simp_rw [hs]
  exact integral_inv_eq_self (fun U => vecActOn (k := k) (J U)) (haarProb d)

open InnerProductSpace ContinuousLinearMap in
/-- The Haar moment as a Weingarten sum of rank-one operators on permutation kets. -/
theorem integral_vecActOn_eq_weingarten_sum {d k : ℕ} (h : k ≤ d) :
    (∫ U, vecActOn (k := k) U ∂haarProb d) =
      ∑ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k),
        (weingartenGram d k)⁻¹ σ π •
          rankOne ℂ (endVec (permOp d σ)) (endVec (permOp d π)) := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨X, rfl⟩ := endVec.surjective x
  rw [integral_vecActOn_endVec]
  obtain ⟨c, hmom, hsys⟩ := weingarten_moment_haar X
  have hc := (weingarten_solution_iff h).mp hsys
  have hlin : endVec (momentOp X) = ∑ σ : Equiv.Perm (Fin k), c σ • endVec (permOp d σ) := by
    simp only [hmom, map_sum, map_smul]
  rw [hlin, hc]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, rankOne_apply,
    smul_smul, inner_endVec_perm_eq_trace, Matrix.mulVec, dotProduct,
    Finset.sum_smul]

end SchurWeyl
