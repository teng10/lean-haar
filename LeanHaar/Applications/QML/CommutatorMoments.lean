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

The swap trace identity turns the two quartic traces into contractions of
`(U† O U)^{⊗2}` against `𝔽 (H ⊗ H)` and `𝔽 (H² ⊗ 1)`. -/
theorem haar_integral_trace_commutator_sq [Fact (2 ≤ d)]
    (O H : Matrix (Fin d) (Fin d) ℂ) :
    (∫ UA, (⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ *
      ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆).trace ∂haarProb d) =
      2 * cSwap d O * ((H.trace) ^ 2 - d * (H * H).trace) := by
  let Y₁ := 𝔽 d * Matrix.piProd fun _ : Fin 2 => H
  let Y₂ := 𝔽 d * Matrix.piProd ![H * H, 1]
  have hpt (UA : Matrix.unitaryGroup (Fin d) ℂ) :
      (⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ *
        ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆).trace =
      2 * (Y₁ * Matrix.piProd fun _ : Fin 2 =>
        star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val).trace -
      2 * (Y₂ * Matrix.piProd fun _ : Fin 2 =>
        star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val).trace := by
    rw [trace_commutator_sq]
    simp only [Y₁, Y₂, Matrix.mul_assoc, ← Matrix.piProd_mul, trace_swap_mul_piProd,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_mul]
  have hint (Y : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
      Integrable (fun UA : Matrix.unitaryGroup (Fin d) ℂ =>
        (Y * Matrix.piProd fun _ : Fin 2 =>
          star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val).trace) (haarProb d) := by
    have h := integrable_linearMap_momentChannel 2 (haarProb d)
      ((Matrix.traceLinearMap (Fin 2 → Fin d) ℂ ℂ).comp (LinearMap.mulLeft ℂ Y))
      (Matrix.piProd fun _ : Fin 2 => O)
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
      ← Matrix.piProd_mul] using h
  simp_rw [hpt]
  rw [integral_sub ((hint Y₁).const_mul 2) ((hint Y₂).const_mul 2),
    integral_const_mul, integral_const_mul,
    haar_integral_trace_piProd_two, haar_integral_trace_piProd_two]
  have hY₁trace : Y₁.trace = (H * H).trace := by
    exact trace_swap_mul_piProd _
  have hY₁swap : (𝔽 d * Y₁).trace = H.trace ^ 2 := by
    simp only [Y₁, ← Matrix.mul_assoc, swap_swap, Matrix.one_mul,
      Matrix.trace_piProd, Fin.prod_univ_two, sq]
  have hY₂trace : Y₂.trace = (H * H).trace := by
    simp only [Y₂, trace_swap_mul_piProd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.mul_one]
  have hY₂swap : (𝔽 d * Y₂).trace = d * (H * H).trace := by
    simp only [Y₂, ← Matrix.mul_assoc, swap_swap, Matrix.one_mul,
      Matrix.trace_piProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.trace_one, Fintype.card_fin, mul_comm]
  rw [hY₁trace, hY₁swap, hY₂trace, hY₂swap]
  ring

end SchurWeyl

end
