import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Exponential
import LeanHaar.Moments.TraceMoments

/-!
# The cost function of a variational quantum algorithm and its Haar moments

The cost is `C(U) = Tr[U† O U ρ] = Tr[U ρ U† O]`. Its derivative along
`U(t) = U_A exp(-itH) U_B` at zero is `i Tr[U_B† [H, U_A† O U_A] U_B ρ]`
for Hermitian `H`. Expectations use ordinary integrals against `SchurWeyl.haarProb`.
-/

noncomputable section

open Matrix MeasureTheory SchurWeyl

namespace QML

variable {d : ℕ}

/-- The cost `C(U) = Tr[U† O U ρ]`, equal by cyclicity to `Tr[U ρ U† O]`. -/
def cost (ρ O : Matrix (Fin d) (Fin d) ℂ) (U : Matrix.unitaryGroup (Fin d) ℂ) : ℂ :=
  (star (U : Matrix (Fin d) (Fin d) ℂ) * O * U.val * ρ).trace

open scoped Matrix.Norms.L2Operator in
/-- For Hermitian `H`, the real derivative of `cost ρ O (U_A exp(-itH) U_B)` at zero
is `i Tr[U_B† [H, U_A† O U_A] U_B ρ]`.
The local `E` packages `exp(-itH)` as a unitary using Mathlib's `expUnitary`. -/
theorem hasDerivAt_cost_exp
    (ρ O H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (UA UB : Matrix.unitaryGroup (Fin d) ℂ) :
    let E (t : ℝ) := selfAdjoint.expUnitary
      ((-t) • (⟨H, hH.isSelfAdjoint⟩ : selfAdjoint _))
    HasDerivAt (fun t => cost ρ O (UA * E t * UB))
      (Complex.I * cost ρ ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ UB) 0 := by
  intro E
  have hE : HasDerivAt (fun t => (E t).val) (-Complex.I • H) 0 := by
    convert hasDerivAt_exp_smul_const (-Complex.I • H) (0 : ℝ) using 1
    · funext t
      change NormedSpace.exp (Complex.I • ((-t) • H)) =
        NormedSpace.exp (t • (-Complex.I • H))
      congr 1
      simp only [neg_smul, smul_neg]
      rw [smul_comm]
    · simp
  let U := fun t => (UA : Matrix (Fin d) (Fin d) ℂ) * (E t).val * UB.val
  have hU : HasDerivAt U (UA.val * (-Complex.I • H) * UB.val) 0 :=
    (hE.const_mul UA.val).mul_const UB.val
  have hprod := ((hU.star.mul_const O).mul hU).mul_const ρ
  have htr := (Matrix.traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 hprod
  convert htr using 1
  · rfl
  · simp [cost, U, E, hH.star_eq, Ring.lie_def, add_mul,
      mul_sub, sub_mul, mul_assoc]
    ring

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
