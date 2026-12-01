/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moments.k1Moment
import LeanHaar.Moments.k2Moment
import LeanHaar.TensorPower.Trace

/-!
# Matrix and trace corollaries of the first two Haar moments

The operator formulas `k1_moment` and `k2_moment` give the first trace moment of a
conjugated matrix and the second moment of its tensor square. The latter is an
identity-plus-swap formula, with coefficients `cId` and `cSwap`, and can be
contracted against any fixed operator on `TensV d 2`.

## Main declarations

* `SchurWeyl.haar_integral_trace_conj`: the first Haar trace moment.
* `SchurWeyl.cId`, `SchurWeyl.cSwap`: the identity and swap coefficients.
* `SchurWeyl.momentOp_diagAction_two`: the second tensor moment.
* `SchurWeyl.haar_integral_trace_comp_actOn_diagAction_two`: its contracted form.
-/

noncomputable section

open Matrix MeasureTheory

namespace SchurWeyl

/-! ### First and second moments -/

variable {d : ℕ}

/-- **First Haar moment.** For any matrices `ρ` and `O`, the Haar average of `Tr[U† ρ U O]` is
`Tr ρ · Tr O / d`. -/
theorem haar_integral_trace_conj [NeZero d] (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U, (conjBy U ρ * O).trace ∂(haarProb d)) = ρ.trace * O.trace / d := by
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      (conjBy U ρ * O).trace
        = LinearMap.trace ℂ (TensV d 1)
            (diagAction d 1 (Matrix.toLin' O) ∘ₗ actOn (diagAction d 1 (Matrix.toLin' ρ)) U) := by
    intro U
    simp only [actOn, diagAction_comp,
      ← Matrix.toLin'_mul, trace_diagAction, Matrix.trace_toLin'_eq, pow_one]
    simpa only [conjBy, Matrix.mul_assoc] using
      (Matrix.trace_mul_comm (conjBy U ρ) O)
  simp_rw [hpt]
  rw [haar_integral_trace_comp_actOn, k1_moment]
  simp only [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul,
    trace_diagAction, Matrix.trace_toLin'_eq, pow_one]
  rw [div_mul_eq_mul_div, mul_comm]

/-- The Weingarten coefficient of the identity in the second Haar moment of `M^{⊗2}`. -/
def cId (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((M.trace) ^ 2 - (d : ℂ)⁻¹ * (M * M).trace) / ((d : ℂ) ^ 2 - 1)

/-- The Weingarten coefficient of the swap in the second Haar moment of `M^{⊗2}`. -/
def cSwap (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((M * M).trace - (d : ℂ)⁻¹ * (M.trace) ^ 2) / ((d : ℂ) ^ 2 - 1)

/-- **Second Haar moment as an operator identity**:
`𝔼_U [(U† M U)^{⊗2}] = cId · 𝟙 + cSwap · 𝔽` on `TensV d 2`.
The tensor square is `diagAction d 2 (Matrix.toLin' M)`. -/
theorem momentOp_diagAction_two [Fact (2 ≤ d)] (M : Matrix (Fin d) (Fin d) ℂ) :
    momentOp (diagAction d 2 (Matrix.toLin' M)) = cId d M • LinearMap.id + cSwap d M • 𝔽 d := by
  have hswap : LinearMap.trace ℂ (TensV d 2)
      (𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' M)) = (M * M).trace := by
    rw [trace_swap_comp_diagAction, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  have hid : LinearMap.trace ℂ (TensV d 2) (diagAction d 2 (Matrix.toLin' M)) = (M.trace) ^ 2 := by
    rw [trace_diagAction, Matrix.trace_toLin'_eq]
  rw [k2_moment d (diagAction d 2 (Matrix.toLin' M))]
  have hsmul : (𝔽 d : Module.End ℂ (TensV d 2)) • diagAction d 2 (Matrix.toLin' M) =
      𝔽 d ∘ₗ diagAction d 2 (Matrix.toLin' M) := rfl
  rw [hsmul, hswap, hid]
  simp only [cId, cSwap, smul_eq_mul]

/-- **Second Haar moment, contracted form.** For any operator `Y` on `TensV d 2`,
`𝔼_U Tr[Y (U† M U)^{⊗2}] = cId · Tr Y + cSwap · Tr(𝔽 Y)`. -/
theorem haar_integral_trace_comp_actOn_diagAction_two [Fact (2 ≤ d)]
    (M : Matrix (Fin d) (Fin d) ℂ) (Y : Module.End ℂ (TensV d 2)) :
    (∫ U, LinearMap.trace ℂ (TensV d 2)
      (Y ∘ₗ actOn (diagAction d 2 (Matrix.toLin' M)) U) ∂(haarProb d))
      = cId d M * LinearMap.trace ℂ (TensV d 2) Y
        + cSwap d M * LinearMap.trace ℂ (TensV d 2) (𝔽 d ∘ₗ Y) := by
  rw [haar_integral_trace_comp_actOn, momentOp_diagAction_two]
  have hcomm : LinearMap.trace ℂ (TensV d 2) (Y ∘ₗ 𝔽 d)
      = LinearMap.trace ℂ (TensV d 2) (𝔽 d ∘ₗ Y) := LinearMap.trace_comp_comm' _ _
  simp [LinearMap.comp_add, LinearMap.comp_smul, hcomm]

end SchurWeyl

end
