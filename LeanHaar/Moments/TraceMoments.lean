/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moments.k1Moment
import LeanHaar.Moments.k2Moment

/-!
# Matrix and trace corollaries of the first two Haar moments

The matrix formulas `k1_moment` and `k2_moment` give the first trace moment of a
conjugated matrix and the second moment of its tensor square. The latter is an
identity-plus-swap formula, with coefficients `cId` and `cSwap`, and can be
contracted against any fixed matrix on two copies.
-/

noncomputable section

open Matrix MeasureTheory

namespace SchurWeyl

variable {d : ℕ}

/-- For any matrices `ρ` and `O`, the Haar average of `Tr[U† ρ U O]` is
`Tr ρ · Tr O / d`. -/
theorem haar_integral_trace_conj [NeZero d] (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U, (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * U.val * O).trace ∂haarProb d) =
      ρ.trace * O.trace / d := by
  have hpt (U : Matrix.unitaryGroup (Fin d) ℂ) :
      ((Matrix.piProd fun _ : Fin 1 => O) *
        ((Matrix.piProd fun _ : Fin 1 => star (U : Matrix (Fin d) (Fin d) ℂ)) *
          (Matrix.piProd fun _ : Fin 1 => ρ) *
            Matrix.piProd fun _ : Fin 1 => (U : Matrix (Fin d) (Fin d) ℂ))).trace =
      (star (U : Matrix (Fin d) (Fin d) ℂ) * ρ * U.val * O).trace := by
    simp only [← Matrix.piProd_mul, Matrix.trace_piProd, Fin.prod_univ_one]
    exact Matrix.trace_mul_comm _ _
  have h := trace_mul_momentChannel 1 (haarProb d)
    (Matrix.piProd fun _ : Fin 1 => O) (Matrix.piProd fun _ : Fin 1 => ρ)
  simp_rw [hpt] at h
  rw [← h, k1_moment]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    Matrix.trace_piProd, Fin.prod_univ_one, smul_eq_mul]
  ring

/-- The identity coefficient in the second Haar moment of `M^{⊗2}`. -/
def cId (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((M.trace) ^ 2 - (d : ℂ)⁻¹ * (M * M).trace) / ((d : ℂ) ^ 2 - 1)

/-- The swap coefficient in the second Haar moment of `M^{⊗2}`. -/
def cSwap (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((M * M).trace - (d : ℂ)⁻¹ * (M.trace) ^ 2) / ((d : ℂ) ^ 2 - 1)

/-- The tensor-square average is `𝔼_U [(U† M U)^{⊗2}] = cId · 1 + cSwap · 𝔽`. -/
theorem momentChannel_piProd_two [Fact (2 ≤ d)] (M : Matrix (Fin d) (Fin d) ℂ) :
    momentChannel 2 (haarProb d) (Matrix.piProd fun _ : Fin 2 => M) =
      cId d M • 1 + cSwap d M • 𝔽 d := by
  rw [k2_moment]
  simp only [trace_swap_mul_piProd, Matrix.trace_piProd, Fin.prod_univ_two, cId, cSwap, sq]

/-- For any two-copy matrix `Y`,
`𝔼_U Tr[Y (U† M U)^{⊗2}] = cId · Tr Y + cSwap · Tr(𝔽 Y)`. -/
theorem haar_integral_trace_piProd_two [Fact (2 ≤ d)]
    (M : Matrix (Fin d) (Fin d) ℂ)
    (Y : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) :
    (∫ U, (Y * Matrix.piProd fun _ : Fin 2 =>
      star (U : Matrix (Fin d) (Fin d) ℂ) * M * U.val).trace ∂haarProb d) =
      cId d M * Y.trace + cSwap d M * (𝔽 d * Y).trace := by
  have h := trace_mul_momentChannel 2 (haarProb d) Y (Matrix.piProd fun _ : Fin 2 => M)
  simp only [← Matrix.piProd_mul] at h
  rw [← h, momentChannel_piProd_two]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm Y (𝔽 d)]

end SchurWeyl
