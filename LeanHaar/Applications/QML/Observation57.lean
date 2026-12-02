import Mathlib.Algebra.Lie.Classical
import LeanHaar.Applications.QML.CostFunction
import LeanHaar.Applications.QML.CommutatorMoments

/-!
# Observation 57: barren plateaus

For two independent Haar-random unitaries `U_A`, `U_B`, a state `ρ` and traceless `O` and `H`,
the gradient expression `∂C = i Tr[U_B ρ U_B† [H, U_A† O U_A]]` has vanishing mean and
square-moment difference `2d ((Tr ρ² - d⁻¹)/(d² - 1)) (Tr O² / (d² - 1)) Tr H²`.

For Hermitian `H`, `hasDerivAt_cost_exp` identifies this expression with the cost derivative.
The statements retain the iterated Haar integrals in the order `U_A`, then `U_B`.
The variance formula is the algebraic square-moment difference `𝔼[∂C²] - 𝔼[∂C]²`
for complex matrices; a real probabilistic interpretation requires additional
real-valuedness and square-integrability results.
-/

noncomputable section

open Matrix MeasureTheory SchurWeyl

namespace QML

/-- **Observation 57 (expectation of the gradient expression).**

For two independent Haar-random unitaries `U_A`, `U_B` and arbitrary matrices
`ρ`, `O`, and `H`, the gradient expression has vanishing mean. No normalization or
tracelessness hypotheses are needed. -/
theorem observation57_expectation (d : ℕ) (hd : 2 ≤ d) (ρ O H : Matrix (Fin d) (Fin d) ℂ) :
    let g (UA UB : Matrix.unitaryGroup (Fin d) ℂ) :=
      Complex.I * cost ρ ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ UB
    (∫ UA, (∫ UB, g UA UB ∂(haarProb d)) ∂(haarProb d)) = 0 := by
  intro g
  have : NeZero d := ⟨by omega⟩
  have hmean_inner : ∀ UA : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ UB, g UA UB ∂(haarProb d)) = 0 := by
    intro UA
    simp only [g]
    rw [integral_const_mul, haar_expectation_cost,
      LieAlgebra.matrix_trace_commutator_zero, mul_zero, zero_div, mul_zero]
  simp [hmean_inner]

/-- **Observation 57 (square-moment difference of the gradient expression).**

For two independent Haar-random unitaries `U_A`, `U_B`, a state `ρ` (`Tr ρ = 1`) and traceless
`O` and `H`, the gradient expression has square-moment difference
`2d ((Tr ρ² - d⁻¹)/(d² - 1)) (Tr O² / (d² - 1)) Tr H²`. -/
theorem observation57_variance (d : ℕ) (hd : 2 ≤ d) (ρ O H : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.trace = 1) (hO : O.trace = 0) (hH : H.trace = 0) :
    let g (UA UB : Matrix.unitaryGroup (Fin d) ℂ) :=
      Complex.I * cost ρ ⁅H, star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val⁆ UB
    (∫ UA, (∫ UB, g UA UB ^ 2 ∂(haarProb d)) ∂(haarProb d))
      - (∫ UA, (∫ UB, g UA UB ∂(haarProb d)) ∂(haarProb d)) ^ 2
      = 2 * d * (((ρ * ρ).trace - (d : ℂ)⁻¹) / ((d : ℂ) ^ 2 - 1))
          * ((O * O).trace / ((d : ℂ) ^ 2 - 1)) * (H * H).trace := by
  intro g
  have : NeZero d := ⟨by omega⟩
  have : Fact (2 ≤ d) := ⟨hd⟩
  let b (M : Matrix (Fin d) (Fin d) ℂ) :=
    ((M * M).trace - (d : ℂ)⁻¹ * (M.trace) ^ 2) / ((d : ℂ) ^ 2 - 1)
  have hmean : (∫ UA, (∫ UB, g UA UB ∂(haarProb d)) ∂(haarProb d)) = 0 :=
    observation57_expectation d hd ρ O H
  -- the inner average over `U_B` of the squared gradient
  have hsq_inner : ∀ UA : Matrix.unitaryGroup (Fin d) ℂ,
      (∫ UB, g UA UB ^ 2 ∂(haarProb d))
        = -(b ρ) * (⁅H, (star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val)⁆ *
          ⁅H, (star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val)⁆).trace := by
    intro UA
    have hsq : ∀ UB : Matrix.unitaryGroup (Fin d) ℂ,
        g UA UB ^ 2 = -(cost ρ ⁅H, (star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val)⁆ UB ^ 2) := by
      intro UB
      simp [g, mul_pow, Complex.I_sq]
    simp_rw [hsq]
    rw [integral_neg]
    have hcost := haar_expectation_cost_sq (d := d) ρ ⁅H, (star (UA : Matrix (Fin d) (Fin d) ℂ) * O * UA.val)⁆
    rw [hcost, LieAlgebra.matrix_trace_commutator_zero]
    dsimp only [b]
    ring
  have hsq : (∫ UA, (∫ UB, g UA UB ^ 2 ∂(haarProb d)) ∂(haarProb d))
      = -(b ρ) * (2 * b O * ((H.trace) ^ 2 - d * (H * H).trace)) := by
    simp only [hsq_inner]
    rw [integral_const_mul, haar_integral_trace_commutator_sq]
  rw [hmean, hsq]
  simp only [b, hρ, hO, hH]
  ring

end QML

end
