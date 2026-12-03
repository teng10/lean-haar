import LeanHaar.Applications.MagicMonotone.FourQubit

/-!
# Stabilizer-purity regressions

The state examples check normalization and tensor coordinates. The literal
schedule is checked as a full channel and against the exact-value theorem.
-/

noncomputable section
open scoped BigOperators Matrix
open MagicMonotone SchurWeyl SchurWeyl.Circuits

namespace LeanHaarTest.MagicMonotone

private theorem oneQubitPurity (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    stabilizerPurity (n := 1) ρ =
      (2 : ℝ)⁻¹ * ∑ a : Fin 1 ⊕ Fin 3, ‖(PauliMatrix.pauliMatrix a * ρ).trace‖ ^ 4 := by
  unfold stabilizerPurity
  simp only [pow_one]
  congr 1
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 1 ⊕ Fin 3)) _ _ ?_
  intro a
  have hP : (Matrix.piProd fun i : Fin 1 => PauliMatrix.pauliMatrix (a i)).submatrix
      (finFunctionFinEquiv.symm : Fin (2 ^ 1) ≃ (Fin 1 → Fin 2))
      finFunctionFinEquiv.symm = PauliMatrix.pauliMatrix (a 0) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply, Fin.prod_univ_one]
    fin_cases i <;> fin_cases j <;> rfl
  rw [hP]
  rfl

/-- A computational-basis pure state has stabilizer purity one. -/
theorem computationalBasisQubitPurity :
    stabilizerPurity (n := 1) (Matrix.single 0 0 (1 : ℂ)) = 1 := by
  rw [oneQubitPurity]
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, PauliMatrix.pauliMatrix,
    Matrix.trace, Matrix.mul_apply, Matrix.single_apply]

/-- The mixed-state extension is not normalized to one on the maximally mixed state. -/
theorem maximallyMixedQubitPurity :
    stabilizerPurity (n := 1) ((2 : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 / 2 := by
  rw [oneQubitPurity]
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, PauliMatrix.pauliMatrix,
    Matrix.trace, Matrix.mul_apply]

/-- The extension uses absolute fourth powers, even for a non-Hermitian matrix. -/
theorem complexMatrixPurity :
    stabilizerPurity (n := 1) (Matrix.single 0 0 (1 + Complex.I)) = 4 := by
  have hnorm : ‖(1 + Complex.I : ℂ)‖ ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  rw [oneQubitPurity]
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, PauliMatrix.pauliMatrix,
    Matrix.trace, Matrix.mul_apply, Matrix.single_apply, hnorm]

/-- The state `( |0⟩ + exp(iπ/4)|1⟩ ) / √2` has stabilizer purity `3/4`. -/
theorem tStateQubitPurity :
    let a : ℂ := (Real.sqrt 2 : ℝ) / 4
    stabilizerPurity (n := 1) (!![1 / 2, a - a * Complex.I;
      a + a * Complex.I, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) = 3 / 4 := by
  intro a
  have hn (z : ℂ) : ‖z‖ ^ 4 = (Complex.normSq z) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.sq_norm]
  rw [oneQubitPurity]
  simp only [hn]
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, PauliMatrix.pauliMatrix,
    Matrix.trace, Matrix.mul_apply, Complex.normSq_apply, a]
  ring_nf
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- The entangled state `( |00⟩ + |11⟩ ) / √2` has stabilizer purity one. -/
theorem bellStatePurity :
    stabilizerPurity (n := 2)
      (!![1 / 2, 0, 0, 1 / 2; 0, 0, 0, 0; 0, 0, 0, 0;
        1 / 2, 0, 0, 1 / 2] : Matrix (Fin 4) (Fin 4) ℂ) = 1 := by
  have hρ : (!![1 / 2, 0, 0, 1 / 2; 0, 0, 0, 0; 0, 0, 0, 0;
      1 / 2, 0, 0, 1 / 2] : Matrix (Fin 4) (Fin 4) ℂ) =
      (1 / 2 : ℂ) • (Matrix.single 0 0 1 + Matrix.single 0 3 1 +
        Matrix.single 3 0 1 + Matrix.single 3 3 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply]
  rw [hρ]
  unfold stabilizerPurity
  dsimp only
  rw [← (finTwoArrowEquiv (Fin 1 ⊕ Fin 3)).symm.sum_comp]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul]
  norm_num [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Matrix.piProd, Fin.prod_univ_two,
    PauliMatrix.pauliMatrix, finFunctionFinEquiv]

/-- The two ring layers give these four ordered gate channels on every input. -/
theorem fourQubitLiteralChannel :
    let sites : Fin 4 → (Fin 2 ↪ Fin 4) :=
      ![⟨![0, 1], by decide⟩, ⟨![2, 3], by decide⟩,
        ⟨![1, 2], by decide⟩, ⟨![3, 0], by decide⟩]
    let matching := fun t (g : Fin 2) =>
      (Function.Embedding.sectR g (Fin 2)).trans (ringPairs 2 t).toEmbedding
    let Φ := fun block : Fin 2 ↪ Fin 4 =>
      momentOp 4 ((haarProb (2 ^ 2)).map (localGate 2 block))
    (List.ofFn fun g => Φ (matching 0 g)).prod *
        (List.ofFn fun g => Φ (matching 1 g)).prod =
      Φ (sites 0) * Φ (sites 1) * Φ (sites 2) * Φ (sites 3) := by
  intro sites matching Φ
  have hs : Fin.append (matching 0) (matching 1) = sites := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← prod_momentOp_append 2 4, hs]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  change Φ (sites 0) * (Φ (sites 1) * (Φ (sites 2) * Φ (sites 3))) = _
  simp only [mul_assoc]

/-- The computed expectation uses these four ordered gates, including the wrap
gate `(3,0)`. This checks the endpoint's schedule, independently of its scalar value. -/
theorem fourQubitLiteralSchedule :
    let sites : Fin 4 → (Fin 2 ↪ Fin 4) :=
      ![⟨![0, 1], by decide⟩, ⟨![2, 3], by decide⟩,
        ⟨![1, 2], by decide⟩, ⟨![3, 0], by decide⟩]
    let U := fun samples : Fin 4 → Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ =>
      (List.ofFn fun i => SchurWeyl.Circuits.localGate 2 (sites i) (samples i)).reverse.prod
    (∫ samples, stabilizerPurity (n := 4)
      ((U samples : Matrix _ _ ℂ) * Matrix.single 0 0 1 * (U samples : Matrix _ _ ℂ)ᴴ)
      ∂MeasureTheory.Measure.pi (fun _ : Fin 4 => SchurWeyl.haarProb (2 ^ 2)) : ℝ) =
      27401 / 120050 := by
  intro sites U
  have hs : Fin.append
      (fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans
        (ringPairs 2 0).toEmbedding)
      (fun g : Fin 2 => (Function.Embedding.sectR g (Fin 2)).trans
        (ringPairs 2 1).toEmbedding) = sites := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := fourQubit_integral_stabilizerPurity_value
  dsimp only at h
  rw [hs] at h
  exact h

end LeanHaarTest.MagicMonotone

/-- info: 'MagicMonotone.fourQubit_twoLayer_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MagicMonotone.fourQubit_twoLayer_moment

/-- info: 'MagicMonotone.fourQubit_integral_stabilizerPurity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MagicMonotone.fourQubit_integral_stabilizerPurity

/-- info: 'MagicMonotone.fourQubit_integral_stabilizerPurity_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MagicMonotone.fourQubit_integral_stabilizerPurity_value
