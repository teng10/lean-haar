/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Moment
import LeanHaar.ForPhyslib.PiProd
import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Stabilizer purity

For a pure `n`-qubit state `ρ`, the stabilizer purity is
`2⁻ⁿ ∑ₚ |Tr(Pₚ ρ)|⁴`. The sum uses the `4ⁿ` phase-free Pauli words,
formed from Physlib's identity, X, Y and Z matrices. The same formula defines
a real-valued polynomial in the real and imaginary entries of any matrix.
It is not an entropy or a claim of monotonicity.
-/

noncomputable section
open MeasureTheory SchurWeyl
open scoped BigOperators Matrix

namespace MagicMonotone

/-- `S(ρ) = 2⁻ⁿ ∑ₚ |Tr(Pₚ ρ)|⁴`, with one representative of each Pauli word:
`Pₚ = ⊗ᵢ σ_{p i}` acts as `σ_{p i}` on qubit `i`, for `p : Fin n → {I, X, Y, Z}`.
On pure density matrices this is the stabilizer purity; the formula also makes
sense for arbitrary matrices. Register coordinates use `finFunctionFinEquiv`. -/
def stabilizerPurity {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  let P := fun a : Fin n → (Fin 1 ⊕ Fin 3) =>
    (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
      finFunctionFinEquiv.symm finFunctionFinEquiv.symm
  (2 ^ n : ℝ)⁻¹ * ∑ a, ‖(P a * ρ).trace‖ ^ 4

/-- Every term in the purity sum is nonnegative. -/
theorem stabilizerPurity_nonneg {n : ℕ} (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    0 ≤ stabilizerPurity ρ := by
  unfold stabilizerPurity
  positivity

/-- Stabilizer purity varies continuously with the state matrix. -/
theorem continuous_stabilizerPurity (n : ℕ) :
    Continuous (stabilizerPurity (n := n)) := by
  unfold stabilizerPurity
  fun_prop

private theorem ofReal_norm_pow_four_of_star_eq {z : ℂ} (hz : star z = z) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = z ^ 4 := by
  have hre : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp hz
  rw [← hre]
  simp only [Complex.norm_real, Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, sq_abs, Complex.ofReal_pow]

/-- For Hermitian states the Pauli expectations are real, so their absolute
fourth powers equal their fourth powers in the complex trace calculation. -/
private theorem stabilizerPurity_eq_sum_trace_pow {n : ℕ}
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : ρ.IsHermitian) :
    let P := fun a : Fin n → (Fin 1 ⊕ Fin 3) =>
      (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    (stabilizerPurity ρ : ℂ) = (2 ^ n : ℂ)⁻¹ * ∑ a, (P a * ρ).trace ^ 4 := by
  intro P
  have hP (a) : (P a)ᴴ = P a := by
    simp only [P, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_piProd,
      PauliMatrix.pauliMatrix_selfAdjoint]
  unfold stabilizerPurity
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [← Complex.ofReal_pow]
  apply ofReal_norm_pow_four_of_star_eq
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, hP,
    Matrix.trace_mul_comm]

private theorem trace_fourth_conjugation {d : ℕ} (ρ P U : Matrix (Fin d) (Fin d) ℂ) :
    ((Matrix.piProd fun _ : Fin 4 => ρ) *
      ((Matrix.piProd fun _ : Fin 4 => Uᴴ) *
        (Matrix.piProd fun _ : Fin 4 => P) *
        Matrix.piProd fun _ : Fin 4 => U)).trace =
      (P * (U * ρ * Uᴴ)).trace ^ 4 := by
  rw [← Matrix.piProd_mul, ← Matrix.piProd_mul, ← Matrix.piProd_mul,
    Matrix.trace_piProd]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Matrix.trace_mul_comm ρ]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Uᴴ]
  simp only [Matrix.mul_assoc]

/-- The averaged stabilizer purity is the fourth moment contracted against
`ρ⊗4`, with `Q = 2⁻ⁿ ∑ₚ P⊗4`. For a probability measure this is an expectation. -/
theorem integral_stabilizerPurity {n : ℕ}
    (μ : Measure (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)) [IsFiniteMeasure μ]
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : ρ.IsHermitian) :
    let P := fun a : Fin n → (Fin 1 ⊕ Fin 3) =>
      (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    let Q := (2 ^ n : ℂ)⁻¹ • ∑ a, Matrix.piProd fun _ : Fin 4 => P a
    ((∫ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
      stabilizerPurity ((U : Matrix _ _ ℂ) * ρ * (U : Matrix _ _ ℂ)ᴴ) ∂μ : ℝ) : ℂ) =
      ((Matrix.piProd fun _ : Fin 4 => ρ) * momentOp 4 μ Q).trace := by
  intro P Q
  rw [trace_mul_momentOp, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [stabilizerPurity_eq_sum_trace_pow _ (Matrix.isHermitian_mul_mul_conjTranspose _ hρ)]
  simp only [Q, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Matrix.star_eq_conjTranspose,
    trace_fourth_conjugation]
  rfl

end MagicMonotone
