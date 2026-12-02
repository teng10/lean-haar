import LeanHaar.Moment

/-!
# Matrix-channel regression tests

Exercise noncommuting chronology, independent samples, degenerate dimensions,
normalization, and Physlib's native CP-order notation.
-/

noncomputable section
open MeasureTheory SchurWeyl
open scoped ComplexOrder

namespace LeanHaarTest.Moment
open SchurWeyl

private def phase : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def flip : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem diracTensorOne (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    momentOp 1 (Measure.dirac U) (Matrix.piProd fun _ : Fin 1 => X) =
      Matrix.piProd fun _ : Fin 1 => star (U : Matrix (Fin 2) (Fin 2) ℂ) * X *
        (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext I J
  rw [momentOp_apply, integral_dirac, ← Matrix.piProd_mul, ← Matrix.piProd_mul]

/-- `P[d] σ` is the matrix of the copy permutation `σ` on `k` copies of `ℂ^d`. -/
local notation:max "P[" d "] " σ:max =>
  (Matrix.permMatrixHom (Equiv.arrowCongr σ (Equiv.refl (Fin d))) : Matrix _ _ ℂ)

/-- `G[d, k]` is the Gram matrix of the vectorized copy-permutation matrices. -/
local notation:max "G[" d ", " k "]" =>
  Matrix.gram ℂ (fun σ : Equiv.Perm (Fin k) => matrixVec (P[d] σ))

/-- The Haar formula retains all dimensions and its full permutation coefficient system. -/
theorem haarMomentCoefficients {d k : ℕ}
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      momentOp k (haarProb d) X = ∑ π, c π • P[d] π ∧
      ∀ σ, (P[d] σ⁻¹ * X).trace = ∑ π, c π * G[d, k] σ π :=
  weingarten_moment_haar k X

/-- For a phase gate, the Heisenberg moment and its trace dual have opposite signs on E₀₁. -/
theorem phaseDualDirection :
    (momentOp 1 (Measure.dirac phase)
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 0) (fun _ => 1) = Complex.I ∧
    ((momentOp 1 (Measure.dirac phase)).dual
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 0) (fun _ => 1) = -Complex.I := by
  constructor
  · rw [diracTensorOne]
    simp only [Matrix.piProd, Matrix.of_apply, Fin.prod_univ_one]
    norm_num [phase, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [dual_momentOp,
      momentOp_congr 1 (Measure.map_dirac' (f := star) continuous_star.measurable phase),
      diracTensorOne]
    simp only [Unitary.coe_star, star_star, Matrix.piProd, Matrix.of_apply,
      Fin.prod_univ_one]
    norm_num [phase, Matrix.mul_apply, Fin.sum_univ_two]

/-- Reversing two noncommuting gates changes the observed matrix entry's sign. -/
theorem noncommutingChronology :
    ((momentOp 1 (Measure.dirac phase) * momentOp 1 (Measure.dirac flip))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = -Complex.I ∧
    (momentOp 1 (Measure.dirac (phase * flip))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = Complex.I := by
  rw [← momentOp_mconv, momentOp_congr 1 (Measure.dirac_mconv_dirac flip phase),
    diracTensorOne, diracTensorOne]
  simp only [Matrix.piProd, Matrix.of_apply, Fin.prod_univ_one]
  norm_num [phase, flip, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two independent point-mass samples specialize the native product-measure law. -/
theorem sampledChronology :
    (momentOp 1 ((Measure.pi (fun i : Fin 2 => Measure.dirac (![phase, flip] i))).map
      (fun samples => (List.ofFn samples).reverse.prod))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = -Complex.I := by
  have h := momentOp_pi 1 (fun i : Fin 2 => Measure.dirac (![phase, flip] i))
    (fun _ => id) (fun _ => measurable_id)
  simp only [Measure.map_id, id_eq] at h
  rw [h]
  simpa [List.ofFn_succ] using noncommutingChronology.1

/-- Finite zero measure gives a CP map, but it is not unital. -/
theorem zeroLaw :
    (momentOp 1 (0 : Measure (Matrix.unitaryGroup (Fin 1) ℂ))).IsCompletelyPositive ∧
      momentOp 1 (0 : Measure (Matrix.unitaryGroup (Fin 1) ℂ)) 1 ≠ 1 := by
  refine ⟨momentOp_isCompletelyPositive 1 0, ?_⟩
  intro h
  have hentry := congrFun₂ h (fun _ => 0) (fun _ => 0)
  simp [momentOp_apply] at hentry

/-- A zero-copy normalized moment is the identity at every base dimension, including zero. -/
theorem zeroCopies {d : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] : momentOp 0 μ = 1 := by
  ext X I J
  simp [momentOp_apply, Matrix.piProd, Matrix.mul_apply]
  exact congrArg₂ X (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- An empty schedule has the identity moment without adding normalization assumptions. -/
theorem emptySchedule :
    momentOp 2 ((Measure.pi
      (fun _ : Fin 0 => (0 : Measure (Matrix.unitaryGroup (Fin 2) ℂ)))).map
        (fun samples => (List.ofFn samples).reverse.prod)) = 1 := by
  have hμ : ((Measure.pi
      (fun _ : Fin 0 => (0 : Measure (Matrix.unitaryGroup (Fin 2) ℂ)))).map
        (fun samples => (List.ofFn samples).reverse.prod)) =
      Measure.dirac (1 : Matrix.unitaryGroup (Fin 2) ℂ) := by
    simp
  rw [momentOp_congr 2 hμ]
  ext X I J
  rw [momentOp_apply, integral_dirac]
  simp

end LeanHaarTest.Moment

namespace LeanHaarTest.Moment

-- The CP-order comparison is a statement about MatrixMaps directly.
theorem haarCPComparison {d k : ℕ} (ε : ℝ) (hε : 0 ≤ ε) :
    MatrixMap.IsCompletelyPositive
      (momentOp k (haarProb d) - ((1 - ε : ℝ) : ℂ) • momentOp k (haarProb d)) := by
  have heq : momentOp k (haarProb d) - ((1 - ε : ℝ) : ℂ) •
      momentOp k (haarProb d) = (ε : ℂ) • momentOp k (haarProb d) := by
    ext X I J
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq]
  exact (momentOp_isCompletelyPositive k (haarProb d)).smul (by exact_mod_cast hε)

end LeanHaarTest.Moment

/-- info: 'SchurWeyl.momentOp_isCompletelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentOp_isCompletelyPositive

/-- info: 'SchurWeyl.momentOp_mconv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentOp_mconv

/-- info: 'SchurWeyl.momentOp_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentOp_pi

/-- info: 'SchurWeyl.momentOp_haar_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentOp_haar_eq_sum

/-- info: 'SchurWeyl.dual_momentOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.dual_momentOp
