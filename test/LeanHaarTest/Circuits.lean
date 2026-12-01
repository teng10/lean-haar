import LeanHaar.Circuits.HaarMoment
import LeanHaar.Circuits.LocalGate
import LeanHaar.Circuits.Layer
import LeanHaar.Circuits.Circuit

/-!
# Circuit API regression tests

These examples exercise chronology, independent occurrences, moments above the local
dimension, and ordered periodic support through the public circuit interfaces.
-/

noncomputable section

open MeasureTheory SchurWeyl SchurWeyl.Circuits
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace LeanHaarTest

private def phaseGate : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def flipGate : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

-- These gates do not commute as actions: this checks a sign that changes with the convention.
theorem heisenbergNoncommutingOrder :
    (star (phaseGate * flipGate).val * !![0, 1; 0, 0] * (phaseGate * flipGate).val :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = Complex.I ∧
    (star phaseGate.val * (star flipGate.val * !![0, 1; 0, 0] * flipGate.val) * phaseGate.val :
      Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -Complex.I := by
  norm_num [phaseGate, flipGate, Matrix.mul_apply, Fin.sum_univ_two]

-- Transfer and Choi matrices have different entries even for a one-qubit phase gate.
theorem transferChoiDistinctEntries :
    MatrixMap.toMatrix (MatrixMap.conj phaseGate.val) (0, 0) (1, 1) = 0 ∧
      (MatrixMap.conj phaseGate.val).choi_matrix (0, 0) (1, 1) = -Complex.I := by
  constructor
  · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (0, 0))
      (transfer_endVec (MatrixMap.conj phaseGate.val) (Matrix.single 1 1 (1 : ℂ)))
    change (MatrixMap.toMatrix (MatrixMap.conj phaseGate.val) *ᵥ
      (fun p : Fin 2 × Fin 2 => Matrix.single 1 1 (1 : ℂ) p.1 p.2)) (0, 0) =
      (MatrixMap.conj phaseGate.val (Matrix.single 1 1 (1 : ℂ))) 0 0 at h
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.single_apply, MatrixMap.conj_apply, phaseGate, Matrix.mul_apply, Matrix.vecMul] using h
  · rw [choi_conj_endVec]
    simp [endVec_apply, phaseGate]

-- Physical gates act in listed order; the Heisenberg channel composes in reverse order.
theorem scheduleChronology {s n : ℕ} (q k : ℕ) (first second : Fin s ↪ Fin n) :
    circuitChannel q k ![first, second] =
      momentChannel k ((haarProb (q ^ s)).map (localGate q first)) *
        momentChannel k ((haarProb (q ^ s)).map (localGate q second)) := by
  simp [circuitChannel, List.ofFn_succ]

-- Reversal holds without disjointness, including repeated or overlapping placements.
theorem twoGateDual {s n : ℕ} (q k : ℕ) (first second : Fin s ↪ Fin n) :
    (circuitChannel q k ![first, second]).dual = circuitChannel q k ![second, first] := by
  rw [dual_circuitChannel]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The new channel interface recovers the Hilbert–Schmidt adjoint of every circuit. -/
theorem circuitTransferAdjoint {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (MatrixMap.toMatrix (circuitChannel q k sites))).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (MatrixMap.toMatrix (circuitChannel q k (fun i => sites i.rev))) := by
  ext x
  obtain ⟨X, rfl⟩ := endVec.surjective x
  rw [adjoint_transfer_endVec, dual_circuitChannel, transfer_endVec]
  simp only [← momentChannel_circuit, momentChannel_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

-- Reusing one placement still samples two independent unitary variables.
theorem repeatedIndependentGate {d D k : ℕ}
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    momentChannel k ((Measure.pi (fun _ : Fin 2 => haarProb d)).map
      (fun samples => (List.ofFn (fun i => J (samples i))).reverse.prod)) =
        momentChannel k ((haarProb d).map J) := by
  rw [momentChannel_pi k _ (fun _ : Fin 2 => (J : _ → _))
    (fun _ => (show Continuous J from J.continuous).measurable)]
  simpa [List.ofFn_succ] using momentChannel_map_haar_idempotent (k := k) J

-- A one-qubit block in a three-qubit register admits the fifth moment.
private def singleSite : (Fin 1 ↪ Fin 3) where
  toFun _ := 1
  inj' _ _ _ := Subsingleton.elim _ _

theorem aboveLocalDimensionIdempotent :
    momentChannel 5 ((haarProb 2).map (localGate 2 singleSite)) *
      momentChannel 5 ((haarProb 2).map (localGate 2 singleSite)) =
        momentChannel 5 ((haarProb 2).map (localGate 2 singleSite)) :=
  momentChannel_map_haar_idempotent (k := 5) (localGate 2 singleSite)

theorem aboveLocalDimensionDual :
    (momentChannel 5 ((haarProb 2).map (localGate 2 singleSite))).dual =
      momentChannel 5 ((haarProb 2).map (localGate 2 singleSite)) :=
  dual_momentChannel_map_haar (k := 5) (localGate 2 singleSite)

-- Two one-site gates leave the third site uncovered.
private def partialSites (g : Fin 2) : Fin 1 ↪ Fin 3 where
  toFun _ := g.castSucc
  inj' _ _ _ := Subsingleton.elim _ _

private theorem partialDisjoint :
    Pairwise fun g h : Fin 2 => Disjoint (Set.range (partialSites g))
      (Set.range (partialSites h)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have hv : i.val = j.val := congrArg (fun x : Fin 3 => x.val) hb.symm
  exact hij (Fin.ext hv)

-- Self-duality and reordering need disjointness, not coverage or a dimension bound.
theorem partialLayerLaws :
    ¬ (3 ≤ 2 ^ 1) ∧ (∀ g, (2 : Fin 3) ∉ Set.range (partialSites g)) ∧
    circuitChannel 2 3 (fun g => partialSites (Fin.revPerm g)) = circuitChannel 2 3 partialSites ∧
      (circuitChannel 2 3 partialSites).dual = circuitChannel 2 3 partialSites :=
  ⟨by decide, by decide,
    circuitChannel_comp_perm_of_disjoint 2 partialSites partialDisjoint Fin.revPerm,
    dual_circuitChannel_of_disjoint 2 partialSites partialDisjoint⟩

private def wrapSites : (Fin 2 ↪ Fin 4) := Function.Embedding.embFinTwo (a := 3) (b := 0) (by decide)

-- The wrapping gate takes site 3 as its first input and site 0 as its second.
theorem wrapEntry (U : Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ) (x y : Fin 4 → Fin 2) :
    localGate 2 wrapSites U (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      U (finFunctionFinEquiv ![x 3, x 0]) (finFunctionFinEquiv ![y 3, y 0]) *
        if x 1 = y 1 ∧ x 2 = y 2 then 1 else 0 := by
  rw [localGate_apply]
  have hread (z : Fin 4 → Fin 2) : z ∘ wrapSites = ![z 3, z 0] := by
    funext a
    fin_cases a <;> rfl
  rw [hread x, hread y]
  congr 1
  congr 1
  simp [wrapSites, Fin.forall_fin_succ, Function.Embedding.embFinTwo_apply_zero,
    Function.Embedding.embFinTwo_apply_one]

-- A changed site outside that wrapping block forces a zero matrix entry.
theorem wrapOutsideEntry (U : Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ) (x y : Fin 4 → Fin 2)
    (h : x 1 ≠ y 1) :
    localGate 2 wrapSites U (finFunctionFinEquiv x) (finFunctionFinEquiv y) = 0 := by
  have hout : (1 : Fin 4) ∉ Set.range wrapSites := by
    change ¬ ∃ a, wrapSites a = 1
    decide
  exact localGate_apply_eq_zero 2 wrapSites U x y 1 hout h

-- Site 0 is the least significant digit in the public register encoding.
theorem registerDigitOrder :
    finFunctionFinEquiv (![1, 0] : Fin 2 → Fin 2) = 1 ∧
      finFunctionFinEquiv (![0, 1] : Fin 2 → Fin 2) = 2 := by decide

-- The full sampled matrix integral accepts arbitrary inputs under its declared norm scope.
theorem circuitArbitraryInput {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n))
    (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ) :
    circuitChannel q k sites X =
      ∫ samples,
        let W := (List.ofFn (fun g => localGate q (sites g) (samples g))).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => W.val)
        Vᴴ * X * V
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) :=
  circuitChannel_apply q k sites X

-- The same independent ensemble is available directly at each matrix entry.
theorem circuitMatrixEntries {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n))
    (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ)
    (i j : Fin k → Fin (q ^ n)) :
    circuitChannel q k sites X i j =
      ∫ samples,
        let W := (List.ofFn (fun g => localGate q (sites g) (samples g))).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => W.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  simpa only [Matrix.conjTranspose_piProd, Matrix.star_eq_conjTranspose] using
    circuitChannel_apply_entry q k sites X i j

-- Gram entries are evaluated by counting index functions: for `d = 5` and `k = 2` the
-- off-diagonal entry is `5`.
theorem gramEntryByCounting :
    weingartenGram 5 2 (Equiv.refl (Fin 2)) (Equiv.swap 0 1) = 5 := by
  rw [weingartenGram_eq_card]
  exact_mod_cast (by decide : Fintype.card {J : Fin 2 → Fin 5 //
    J ∘ (Equiv.refl (Fin 2)).symm = J ∘ (Equiv.swap (0 : Fin 2) 1).symm} = 5)

-- Distinct matchings leave six free binary coordinates, hence 64 fixed basis configurations.
theorem crossMatchingTrace :
    ((sitePerm 2 ![(1 : Equiv.Perm (Fin 2)), 1, Equiv.swap 0 1, Equiv.swap 0 1])ᴴ *
      sitePerm 2 ![Equiv.swap 0 1, 1, 1, Equiv.swap 0 1]).trace = (64 : ℂ) := by
  rw [trace_sitePerm_conjTranspose_mul, Fin.prod_univ_four]
  norm_num [weingartenGram_eq_card]
  norm_cast

-- Three independent two-qubit gates depolarize every input on the six-qubit register.
theorem oneCopyMatching
    (X : Matrix (Fin 1 → Fin 64) (Fin 1 → Fin 64) ℂ) :
    circuitChannel 2 1 (fun g : Fin 3 => (Function.Embedding.sectR g (Fin 2)).trans
      (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).toEmbedding) X = (X.trace / 64) • 1 := by
  rw [circuitChannel_eq_weingarten_sum 2 (by decide)
    (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6), Fintype.sum_unique, Fintype.sum_unique]
  have hinv : (weingartenGram 4 1)⁻¹ (default : Equiv.Perm (Fin 1)) default = (1 / 4 : ℂ) := by
    rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_subsingleton, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv', weingartenGram_apply_self,
      pow_one]
    norm_num
  have hone : (fun i => (default : Fin 3 → Equiv.Perm (Fin 1))
      ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm i).1) = fun _ => 1 :=
    funext fun i => Subsingleton.elim _ _
  rw [hone, sitePerm_one]
  simp only [show 2 ^ 2 = 4 by decide, Pi.default_apply, hinv,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.conjTranspose_one,
    Matrix.one_mul]
  norm_num [div_eq_mul_inv, mul_comm]

-- A uniform site permutation is the ordinary permutation matrix on the copies.
theorem sitePermUniform (σ : Equiv.Perm (Fin 4)) :
    sitePerm (n := 4) 2 (fun _ => σ) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 16))) :=
  sitePerm_const (q := 2) (n := 4) σ

-- Idempotence holds for a partial matching above the local stable range.
theorem partialLayerIdempotent :
    circuitChannel 2 3 partialSites * circuitChannel 2 3 partialSites =
      circuitChannel 2 3 partialSites :=
  circuitChannel_mul_self_of_disjoint 2 partialSites partialDisjoint

-- Global averaging absorbs this partial layer on either side.
theorem partialGlobalAbsorption :
    circuitChannel 2 3 partialSites * momentChannel 3 (haarProb (2 ^ 3)) *
      circuitChannel 2 3 partialSites = momentChannel 3 (haarProb (2 ^ 3)) := by
  rw [circuitChannel_mul_haar, haar_mul_circuitChannel]

-- Empty schedules act as identity at every register dimension and copy count.
theorem emptyCircuit {s n : ℕ} (q k : ℕ) :
    circuitChannel (s := s) (n := n) q k (Fin.elim0 : Fin 0 → (Fin s ↪ Fin n)) = 1 := by
  simp [circuitChannel]

-- Zero copies give the scalar identity channel for any schedule and register dimension.
theorem zeroCopyCircuit {s n length : ℕ} (q : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) : circuitChannel q 0 sites = 1 := by
  rw [← momentChannel_circuit]
  ext X I J
  simp [momentChannel_apply, Matrix.piProd, Matrix.mul_apply]
  exact congrArg₂ X (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The Heisenberg CP lower bound is equivalent to Choi positivity in the Schrödinger picture. -/
theorem circuitCPComparison {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) (ε : ℝ) :
    (circuitChannel q k sites -
      ((1 - ε : ℝ) : ℂ) • momentChannel k (haarProb (q ^ n))).IsCompletelyPositive ↔
      (circuitChannel q k (fun i => sites i.rev) -
        ((1 - ε : ℝ) : ℂ) • momentChannel k (haarProb (q ^ n))).choi_matrix.PosSemidef := by
  rw [← MatrixMap.choi_PSD_iff_CP_map]
  have hd :
      (circuitChannel q k sites - ((1 - ε : ℝ) : ℂ) • momentChannel k (haarProb (q ^ n))).dual =
        circuitChannel q k (fun i => sites i.rev) -
          ((1 - ε : ℝ) : ℂ) • momentChannel k (haarProb (q ^ n)) := by
    apply MatrixMap.dual_unique
    intro A B
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]
    rw [MatrixMap.Dual.trace_eq (circuitChannel q k sites) A B,
      MatrixMap.Dual.trace_eq (momentChannel k (haarProb (q ^ n))) A B,
      dual_circuitChannel, dual_momentChannel_haar]
  constructor
  · intro h
    simpa only [hd] using h.dual
  · intro h
    have h' := h.dual
    rw [← hd, MatrixMap.dual_dual] at h'
    exact h'

end LeanHaarTest

/-- info: 'SchurWeyl.Circuits.momentChannel_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.momentChannel_circuit

/-- info: 'SchurWeyl.Circuits.localGate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.localGate_apply

/-- info: 'LeanHaarTest.aboveLocalDimensionIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanHaarTest.aboveLocalDimensionIdempotent

/-- info: 'SchurWeyl.dual_momentChannel_map_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.dual_momentChannel_map_haar

/-- info: 'SchurWeyl.Circuits.circuitChannel_mul_self_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.circuitChannel_mul_self_of_disjoint

/-- info: 'SchurWeyl.Circuits.circuitChannel_mul_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.circuitChannel_mul_haar

/-- info: 'SchurWeyl.Circuits.haar_mul_circuitChannel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.haar_mul_circuitChannel
