/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moment
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Haar channels along a placement

A continuous homomorphism `J : U(d) → U(D)` places a sampled Haar gate into a
larger system. Its law is `(haarProb d).map J`, and its channel is the existing
`momentChannel` of that law. These averages absorb the placed gates, are idempotent,
and are self-dual for the trace pairing. No surjectivity or dimension bound is needed.
-/

noncomputable section
open MeasureTheory
open scoped Matrix
namespace SchurWeyl
variable {d D : ℕ}

private theorem map_haarProb_mul_left
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ((haarProb d).map J).map (fun V => J U * V) = (haarProb d).map J := by
  have hJ : Measurable J := J.continuous.measurable
  rw [Measure.map_map (measurable_const_mul _) hJ]
  have h : (fun V => J U * V) ∘ J = J ∘ (fun V => U * V) := by
    funext V
    simp
  rw [h, ← Measure.map_map hJ (measurable_const_mul _),
    map_mul_left_eq_self]

private theorem map_haarProb_mul_right
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ((haarProb d).map J).map (fun V => V * J U) = (haarProb d).map J := by
  have hJ : Measurable J := J.continuous.measurable
  rw [Measure.map_map (measurable_mul_const _) hJ]
  have h : (fun V => V * J U) ∘ J = J ∘ (fun V => V * U) := by
    funext V
    simp
  rw [h, ← Measure.map_map hJ (measurable_mul_const _),
    map_mul_right_eq_self]

/-- A Haar average along a continuous placement absorbs each placed gate on the left. -/
theorem conj_mul_momentChannel_map_haar (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    MatrixMap.conj ((Matrix.piProd fun _ : Fin k => (J U).val)ᴴ) *
      momentChannel k ((haarProb d).map J) = momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_dirac, ← momentChannel_mconv]
  apply momentChannel_congr
  rw [Measure.mconv_dirac]
  exact map_haarProb_mul_right J U

/-- A Haar average along a continuous placement absorbs each placed gate on the right. -/
theorem momentChannel_map_haar_mul_conj (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    momentChannel k ((haarProb d).map J) *
      MatrixMap.conj ((Matrix.piProd fun _ : Fin k => (J U).val)ᴴ) =
        momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_dirac, ← momentChannel_mconv]
  apply momentChannel_congr
  rw [Measure.dirac_mconv]
  exact map_haarProb_mul_left J U

/-- Averaging independent Haar gates from the same placement twice equals averaging once. -/
theorem momentChannel_map_haar_idempotent (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    momentChannel k ((haarProb d).map J) * momentChannel k ((haarProb d).map J) =
      momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_mconv]
  apply momentChannel_congr
  have hmap : (haarProb d ∗ₘ haarProb d).map J =
      ((haarProb d).map J) ∗ₘ ((haarProb d).map J) :=
    Measure.map_mconv_monoidHom J.toMonoidHom J.continuous.measurable
  rw [← hmap]
  have h : haarProb d ∗ₘ haarProb d = haarProb d := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_mconv hf]
    simp_rw [lintegral_mul_left_eq_self]
    simp
  rw [h]

/-- Inversion invariance makes every placed Haar channel self-dual for the trace pairing. -/
theorem dual_momentChannel_map_haar (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    MatrixMap.dual (momentChannel k ((haarProb d).map J)) =
      momentChannel k ((haarProb d).map J) := by
  rw [dual_momentChannel]
  apply momentChannel_congr
  have hJ : Measurable J := J.continuous.measurable
  rw [Measure.map_map continuous_star.measurable hJ]
  have h : star ∘ J = J ∘ Inv.inv := by
    funext U
    simp [Unitary.star_eq_inv, map_inv]
  rw [h, ← Measure.map_map hJ measurable_inv,
    Measure.map_inv_eq_self]

end SchurWeyl
