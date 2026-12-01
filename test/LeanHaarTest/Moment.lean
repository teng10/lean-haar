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
    momentChannel 1 (Measure.dirac U) (Matrix.piProd fun _ : Fin 1 => X) =
      Matrix.piProd fun _ : Fin 1 => star (U : Matrix (Fin 2) (Fin 2) ℂ) * X *
        (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext I J
  rw [momentChannel_apply, integral_dirac, ← Matrix.piProd_mul, ← Matrix.piProd_mul]

/-- Reversing two noncommuting gates changes the observed matrix entry's sign. -/
theorem noncommutingChronology :
    ((momentChannel 1 (Measure.dirac phase) * momentChannel 1 (Measure.dirac flip))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = -Complex.I ∧
    (momentChannel 1 (Measure.dirac (phase * flip))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = Complex.I := by
  rw [← momentChannel_mconv, momentChannel_congr 1 (Measure.dirac_mconv_dirac flip phase),
    diracTensorOne, diracTensorOne]
  simp only [Matrix.piProd, Matrix.of_apply, Fin.prod_univ_one]
  norm_num [phase, flip, Matrix.UnitaryGroup.mul_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two independent point-mass samples specialize the native product-measure law. -/
theorem sampledChronology :
    (momentChannel 1 ((Measure.pi (fun i : Fin 2 => Measure.dirac (![phase, flip] i))).map
      (fun samples => (List.ofFn samples).reverse.prod))
      (Matrix.piProd fun _ : Fin 1 => !![0, 1; 0, 0]))
      (fun _ => 1) (fun _ => 0) = -Complex.I := by
  have h := momentChannel_pi 1 (fun i : Fin 2 => Measure.dirac (![phase, flip] i))
    (fun _ => id) (fun _ => measurable_id)
  simp only [Measure.map_id, id_eq] at h
  rw [h]
  simpa [List.ofFn_succ] using noncommutingChronology.1

/-- Finite zero measure gives a CP map, but it is not unital. -/
theorem zeroLaw :
    (momentChannel 1 (0 : Measure (Matrix.unitaryGroup (Fin 1) ℂ))).IsCompletelyPositive ∧
      momentChannel 1 (0 : Measure (Matrix.unitaryGroup (Fin 1) ℂ)) 1 ≠ 1 := by
  refine ⟨momentChannel_isCompletelyPositive 1 0, ?_⟩
  intro h
  have hentry := congrFun₂ h (fun _ => 0) (fun _ => 0)
  simp [momentChannel_apply] at hentry

/-- A zero-copy normalized moment is the identity at every base dimension, including zero. -/
theorem zeroCopies {d : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] : momentChannel 0 μ = 1 := by
  ext X I J
  simp [momentChannel_apply, Matrix.piProd, Matrix.mul_apply]
  exact congrArg₂ X (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- An empty schedule has the identity moment without adding normalization assumptions. -/
theorem emptySchedule :
    momentChannel 2 ((Measure.pi
      (fun _ : Fin 0 => (0 : Measure (Matrix.unitaryGroup (Fin 2) ℂ)))).map
        (fun samples => (List.ofFn samples).reverse.prod)) = 1 := by
  have hμ : ((Measure.pi
      (fun _ : Fin 0 => (0 : Measure (Matrix.unitaryGroup (Fin 2) ℂ)))).map
        (fun samples => (List.ofFn samples).reverse.prod)) =
      Measure.dirac (1 : Matrix.unitaryGroup (Fin 2) ℂ) := by
    simp
  rw [momentChannel_congr 2 hμ]
  ext X I J
  rw [momentChannel_apply, integral_dirac]
  simp

end LeanHaarTest.Moment

namespace LeanHaarTest.Moment

-- The CP-order comparison is a statement about MatrixMaps directly.
theorem haarCPComparison {d k : ℕ} (ε : ℝ) (hε : 0 ≤ ε) :
    MatrixMap.IsCompletelyPositive
      (momentChannel k (haarProb d) - ((1 - ε : ℝ) : ℂ) • momentChannel k (haarProb d)) := by
  have heq : momentChannel k (haarProb d) - ((1 - ε : ℝ) : ℂ) •
      momentChannel k (haarProb d) = (ε : ℂ) • momentChannel k (haarProb d) := by
    ext X I J
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [heq]
  exact (momentChannel_isCompletelyPositive k (haarProb d)).smul (by exact_mod_cast hε)

end LeanHaarTest.Moment

/-- info: 'SchurWeyl.momentChannel_isCompletelyPositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentChannel_isCompletelyPositive

/-- info: 'SchurWeyl.momentChannel_mconv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentChannel_mconv

/-- info: 'SchurWeyl.momentChannel_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentChannel_pi

/-- info: 'SchurWeyl.momentChannel_haar_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentChannel_haar_eq_sum

/-- info: 'SchurWeyl.dual_momentChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.dual_momentChannel

/-- info: 'SchurWeyl.momentChannel_eq_momentOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.momentChannel_eq_momentOp
