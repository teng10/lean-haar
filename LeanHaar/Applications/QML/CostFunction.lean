import LeanHaar.Moments.TraceMoments

/-!
# The cost function of a variational quantum algorithm and its Haar moments

The cost is `C(U) = Tr[U† O U ρ] = Tr[U ρ U† O]`, and the gradient expression is
`∂C = i Tr[U_B† [H, U_A† O U_A] U_B ρ]`. Expectations use ordinary integrals
against `SchurWeyl.haarProb`.
-/

noncomputable section

open Matrix MeasureTheory SchurWeyl

namespace QML

variable {d : ℕ}

/-- The cost `C(U) = Tr[U† O U ρ]`, equal by cyclicity to `Tr[U ρ U† O]`. -/
def cost (ρ O : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  (star (U : Matrix (Fin d) (Fin d) ℂ) * O * U.val * ρ).trace

/-- The gradient expression `∂C = i Tr[U_B† [H, U_A† O U_A] U_B ρ]` for a circuit split
as `U = U_A U_B`, with generator `H`. Identifying this with a derivative of a
parameterized circuit requires a separate theorem. -/
def gradient (ρ O H : Matrix (Fin d) (Fin d) ℂ)
    (UA UB : Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  Complex.I * (star (UB : Matrix (Fin d) (Fin d) ℂ) *
    ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ * UB.val * ρ).trace

/-- The expectation of the cost is `Tr ρ · Tr O / d`. -/
theorem haar_expectation_cost [NeZero d] (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    (∫ U, cost ρ O U ∂haarProb d) = ρ.trace * O.trace / d := by
  simpa only [cost, mul_comm] using haar_integral_trace_conj O ρ

/-- The second moment of the cost function. -/
theorem haar_expectation_cost_sq [Fact (2 ≤ d)] (ρ O : Matrix (Fin d) (Fin d) ℂ) :
    let a := ((ρ.trace) ^ 2 - (d : ℂ)⁻¹ * (ρ * ρ).trace) / ((d : ℂ) ^ 2 - 1)
    let b := ((ρ * ρ).trace - (d : ℂ)⁻¹ * (ρ.trace) ^ 2) / ((d : ℂ) ^ 2 - 1)
    (∫ U, cost ρ O U ^ 2 ∂haarProb d) = a * (O.trace) ^ 2 + b * (O * O).trace := by
  dsimp only
  have hpt (U : Matrix.unitaryGroup (Fin d) ℂ) :
      cost ρ O U ^ 2 =
        ((Matrix.piProd fun _ : Fin 2 => ρ) * Matrix.piProd fun _ : Fin 2 =>
          star (U : Matrix (Fin d) (Fin d) ℂ) * O * U.val).trace := by
    simp only [← Matrix.piProd_mul, Matrix.trace_piProd, Fin.prod_univ_two]
    rw [Matrix.trace_mul_comm]
    simp only [cost, sq]
  simp_rw [hpt]
  rw [haar_integral_trace_piProd_two]
  simp only [Matrix.trace_piProd, Fin.prod_univ_two, trace_swap_mul_piProd,
    div_eq_mul_inv]
  ring

end QML
