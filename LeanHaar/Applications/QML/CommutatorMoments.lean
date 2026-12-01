/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moments.TraceMoments

/-!
# Haar commutator moments for the QML gradient calculation

Observation 57 uses the average of `Tr([H, U† O U]²)`. This file derives it from
the second Haar moment directly, using the swap trace identity. The calculation
applies to arbitrary matrices `O` and `H`.

## Main declarations

* `SchurWeyl.haar_integral_trace_commutator_sq`: the squared-commutator average.
-/

noncomputable section

open Matrix MeasureTheory

namespace SchurWeyl

variable {d : ℕ}

/-! ### Commutator averages -/

/-- Expand the trace of a squared commutator using cyclicity of the matrix trace. -/
private theorem trace_commutator_sq (A B : Matrix (Fin d) (Fin d) ℂ) :
    (⁅A, B⁆ * ⁅A, B⁆).trace = 2 * (A * B * (A * B)).trace - 2 * (A * A * (B * B)).trace := by
  have cycle : ∀ W X Y Z : Matrix (Fin d) (Fin d) ℂ,
      (W * X * (Y * Z)).trace = (Z * W * (X * Y)).trace := by
    intro W X Y Z
    have hassoc : W * X * (Y * Z) = W * X * Y * Z := by simp [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  have h1 : (A * B * (B * A)).trace = (A * A * (B * B)).trace := cycle A B B A
  have h2 : (B * A * (A * B)).trace = (A * A * (B * B)).trace :=
    (Matrix.trace_mul_comm (B * A) (A * B)).trans h1
  have h3 : (B * A * (B * A)).trace = (A * B * (A * B)).trace := cycle B A B A
  rw [Ring.lie_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, h1, h2, h3]
  ring

/-- The Haar average of `Tr([H, U† O U]²)` for arbitrary matrices `O` and `H`.

The swap trick turns the two quartic traces into contractions of `(U† O U)^{⊗2}` against the
fixed operators `𝔽 (H ⊗ H)` and `𝔽 (H² ⊗ 1)`, which the second Haar moment evaluates. -/
theorem haar_integral_trace_commutator_sq [Fact (2 ≤ d)]
    (O H : Matrix (Fin d) (Fin d) ℂ) :
    (∫ UA, (⁅H, conjBy UA O⁆ * ⁅H, conjBy UA O⁆).trace ∂(haarProb d))
      = 2 * cSwap d O * ((H.trace) ^ 2 - d * (H * H).trace) := by
  have hconj : ∀ UA : Matrix.unitaryGroup (Fin d) ℂ,
      diagAction d 2 (Matrix.toLin' (conjBy UA O)) =
        actOn (diagAction d 2 (Matrix.toLin' O)) UA := by
    intro UA
    simp only [actOn, diagAction_comp,
      ← Matrix.toLin'_mul, conjBy, Matrix.mul_assoc]
  have hpt : ∀ UA : Matrix.unitaryGroup (Fin d) ℂ,
      (⁅H, conjBy UA O⁆ * ⁅H, conjBy UA O⁆).trace
        = 2 * LinearMap.trace ℂ (TensV d 2)
            ((𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H)) ∘ₗ
              actOn (diagAction d 2 (Matrix.toLin' O)) UA)
          - 2 * LinearMap.trace ℂ (TensV d 2)
            ((𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id]) ∘ₗ
              actOn (diagAction d 2 (Matrix.toLin' O)) UA) := by
    intro UA
    have h₁ : LinearMap.trace ℂ (TensV d 2)
        ((𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H)) ∘ₗ
          diagAction d 2 (Matrix.toLin' (conjBy UA O)))
          = (H * conjBy UA O * (H * conjBy UA O)).trace := by
      rw [LinearMap.comp_assoc, diagAction_comp, trace_swap_comp_diagAction]
      simp only [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
    have h₂ : LinearMap.trace ℂ (TensV d 2)
        ((𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id]) ∘ₗ
          diagAction d 2 (Matrix.toLin' (conjBy UA O)))
          = (H * H * (conjBy UA O * conjBy UA O)).trace := by
      rw [LinearMap.comp_assoc, diagAction_apply, ← PiTensorProduct.map_comp,
        trace_swap_comp_piTensorProduct_map]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        LinearMap.id_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, Matrix.mul_assoc]
    rw [trace_commutator_sq, ← hconj UA, h₁, h₂]
  simp_rw [hpt]
  rw [integral_sub
      ((integrable_trace_comp_actOn (𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H))
        (diagAction d 2 (Matrix.toLin' O))).const_mul 2)
      ((integrable_trace_comp_actOn (𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id])
        (diagAction d 2 (Matrix.toLin' O))).const_mul 2),
    integral_const_mul, integral_const_mul,
    haar_integral_trace_comp_actOn_diagAction_two O (𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H)),
    haar_integral_trace_comp_actOn_diagAction_two O
      (𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id])]
  have hY₁trace : LinearMap.trace ℂ (TensV d 2)
      (𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H)) = (H * H).trace := by
    rw [trace_swap_comp_diagAction, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  have hY₁swap : LinearMap.trace ℂ (TensV d 2) (𝔽 d ∘ₗ 𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' H))
      = (H.trace) ^ 2 := by
    rw [← LinearMap.comp_assoc, swap_swap, LinearMap.id_comp, trace_diagAction,
      Matrix.trace_toLin'_eq]
  have hY₂trace : LinearMap.trace ℂ (TensV d 2)
      (𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id])
      = (H * H).trace := by
    rw [trace_swap_comp_piTensorProduct_map]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.comp_id,
      Matrix.trace_toLin'_eq]
  have hY₂swap : LinearMap.trace ℂ (TensV d 2)
      (𝔽 d ∘ₗ 𝔽 d ∘ₗ PiTensorProduct.map ![Matrix.toLin' (H * H), LinearMap.id])
      = d * (H * H).trace := by
    rw [← LinearMap.comp_assoc, swap_swap, LinearMap.id_comp, trace_piTensorProduct_map]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.trace_toLin'_eq]
    simp [LinearMap.trace_id, mul_comm]
  rw [hY₁trace, hY₁swap, hY₂trace, hY₂swap]
  ring

end SchurWeyl

end
