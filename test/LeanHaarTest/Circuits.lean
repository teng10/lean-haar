import LeanHaar.TensorPower.Trace
import LeanHaar.Circuits.HaarMoment
import LeanHaar.Circuits.LocalGate
import LeanHaar.Circuits.Layer
import Mathlib.Logic.Equiv.Fin.Rotate
import LeanHaar.Circuits.Circuit
import LeanHaar.Applications.MagicMonotone.HaarLayers

/-!
# Circuit API regression tests

These examples exercise chronology, independent occurrences, moments above the local
dimension, and ordered periodic support through the public circuit interfaces.
-/

noncomputable section

open MeasureTheory SchurWeyl SchurWeyl.Circuits

namespace LeanHaarTest

local notation "pairingA" => (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)
local notation "pairingB" => Equiv.trans pairingA (finRotate 4)
local notation "sitesA" => (fun g : Fin 2 =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2)) (Equiv.toEmbedding pairingA))
local notation "sitesB" => (fun g : Fin 2 =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2)) (Equiv.toEmbedding pairingB))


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
    (SchurWeyl.conjBy (phaseGate * flipGate) !![0, 1; 0, 0]) 1 0 = Complex.I ∧
      (SchurWeyl.conjBy phaseGate (SchurWeyl.conjBy flipGate !![0, 1; 0, 0])) 1 0 = -Complex.I := by
  norm_num [SchurWeyl.conjBy, phaseGate, flipGate, Matrix.mul_apply, Fin.sum_univ_two]

-- Physical gates act in listed order; their Heisenberg actions compose in reverse order.
theorem scheduleChronology {s n : ℕ} (q k : ℕ) (first second : Fin s ↪ Fin n) :
    circuitMoment q k ![first, second] =
      (∫ U, vecActOn (k := k) (localGate q first U) ∂haarProb (q ^ s)) *
        (∫ U, vecActOn (k := k) (localGate q second U) ∂haarProb (q ^ s)) := by
  simp [circuitMoment, List.ofFn_succ]

-- Reusing one placement still samples two independent unitary variables.
theorem repeatedIndependentGate {d D k : ℕ}
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    (∫ samples : Fin 2 → Matrix.unitaryGroup (Fin d) ℂ,
      vecActOn (k := k) (List.ofFn (fun i => J (samples i))).reverse.prod
      ∂Measure.pi (fun _ : Fin 2 => haarProb d)) =
        ∫ U, vecActOn (k := k) (J U) ∂haarProb d := by
  have hprod (samples : Fin 2 → Matrix.unitaryGroup (Fin d) ℂ) :
      vecActOn (k := k) (List.ofFn (fun i => J (samples i))).reverse.prod =
        (List.ofFn (fun i => vecActOn (k := k) (J (samples i)))).prod := by
    simp [List.ofFn_succ, vecActOn_mul]
  simp_rw [hprod]
  rw [integral_list_prod (fun _ : Fin 2 => fun U => vecActOn (k := k) (J U))
    (fun _ => vecActOn.continuous.comp J.continuous)]
  simpa [List.ofFn_succ] using integral_vecActOn_comp_mul_self (k := k) J

-- A one-qubit block in a three-qubit register admits the fifth moment.
private def singleSite : (Fin 1 ↪ Fin 3) where
  toFun _ := 1
  inj' _ _ _ := Subsingleton.elim _ _

theorem aboveLocalDimensionIdempotent :
    (∫ U, vecActOn (k := 5) (localGate 2 singleSite U) ∂haarProb 2) *
      (∫ U, vecActOn (k := 5) (localGate 2 singleSite U) ∂haarProb 2) =
        ∫ U, vecActOn (k := 5) (localGate 2 singleSite U) ∂haarProb 2 :=
  integral_vecActOn_comp_mul_self (k := 5) (localGate 2 singleSite)

theorem aboveLocalDimensionAdjoint :
    (∫ U, vecActOn (k := 5) (localGate 2 singleSite U) ∂haarProb 2).adjoint =
      ∫ U, vecActOn (k := 5) (localGate 2 singleSite U) ∂haarProb 2 :=
  integral_vecActOn_comp_adjoint _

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

-- The third moment exceeds the one-site gate dimension, and site 2 is uncovered.
-- Order independence and self-adjointness still require only disjointness.
theorem partialLayerLaws :
    ¬ (3 ≤ 2 ^ 1) ∧ (∀ g, (2 : Fin 3) ∉ Set.range (partialSites g)) ∧
    circuitMoment 2 3 (fun g => partialSites (Fin.revPerm g)) = circuitMoment 2 3 partialSites ∧
      (circuitMoment 2 3 partialSites).adjoint = circuitMoment 2 3 partialSites :=
  ⟨by decide, by decide,
    circuitMoment_comp_perm_of_disjoint 2 partialSites partialDisjoint Fin.revPerm,
    circuitMoment_adjoint_of_disjoint 2 partialSites partialDisjoint⟩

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

-- General circuits accept arbitrary input operators through vectorization.
theorem circuitArbitraryInput {s n length : ℕ} (q k : ℕ) (sites : Fin length → (Fin s ↪ Fin n))
    (X : Module.End ℂ (TensV (q ^ n) k)) :
    circuitMoment q k sites (endVec X) =
      ∫ samples, endVec (actOn X ((List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod))
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) :=
  circuitMoment_endVec q k sites X

-- The same ensemble formula is available directly for ordinary matrix entries.
theorem circuitMatrixEntries {s n length : ℕ} (q k : ℕ) (sites : Fin length → (Fin s ↪ Fin n))
    (X : Module.End ℂ (TensV (q ^ n) k)) (i j : Fin k → Fin (q ^ n)) :
    LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) ((endVec.symm.conj ((circuitMoment q k sites)).toLinearMap) X) i j =
      ∫ samples, LinearMap.toMatrix (tensorBasis (q ^ n) k) (tensorBasis (q ^ n) k) (actOn X ((List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod)) i j
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  rw [LinearEquiv.conj_apply_apply]
  rw [LinearEquiv.symm_symm, ContinuousLinearMap.coe_coe,
    ← endVec_apply _ (i, j)]
  rw [LinearEquiv.apply_symm_apply]
  exact circuitMoment_endVec_apply q k sites X i j

-- Gram entries are evaluated by counting index functions: for `d = 5` and `k = 2` the
-- off-diagonal entry is `5`.
theorem gramEntryByCounting :
    weingartenGram 5 2 (Equiv.refl (Fin 2)) (Equiv.swap 0 1) = 5 := by
  rw [weingartenGram_eq_card]
  exact_mod_cast (by decide : Fintype.card {J : Fin 2 → Fin 5 //
    J ∘ (Equiv.refl (Fin 2)).symm = J ∘ (Equiv.swap (0 : Fin 2) 1).symm} = 5)

-- Three independent two-qubit gates depolarize all six qubits at one copy.
theorem oneCopyMatching :
    circuitMoment 2 1 (fun g : Fin 3 => (Function.Embedding.sectR g (Fin 2)).trans
      (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).toEmbedding) = (1 / 64 : ℂ) •
      InnerProductSpace.rankOne ℂ (endVec (1 : Module.End ℂ (TensV 64 1))) (endVec 1) := by
  rw [circuitMoment_eq_weingarten_sum 2 (by decide)
    (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6), Fintype.sum_unique, Fintype.sum_unique]
  have hinv : (weingartenGram 4 1)⁻¹ (default : Equiv.Perm (Fin 1)) default = (1 / 4 : ℂ) := by
    rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_subsingleton, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv', weingartenGram_apply_self,
      pow_one]
    norm_num
  have hone : (fun i => (default : Fin 3 → Equiv.Perm (Fin 1)) ((finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).symm i).1) = fun _ => 1 :=
    funext fun i => Subsingleton.elim _ _
  rw [hone, sitePerm_one]
  simp only [show 2 ^ 2 = 4 by decide, Pi.default_apply, hinv,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

-- A uniform permutation of each qubit agrees with the core permutation of the copies.
theorem sitePermUniform (σ : Equiv.Perm (Fin 4)) :
    sitePerm (n := 4) 2 (fun _ => σ) = permOp 16 σ :=
  sitePerm_const (q := 2) (n := 4) σ

-- Each sample acts on its stated ordered pair, in the register's actual bit coordinates.
theorem layerUnitaryAEntries
    (p : Matrix.unitaryGroup (Fin 4) ℂ × Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin 4 → Fin 2) :
    MagicMonotone.layerUnitaryA p (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      p.1 (finFunctionFinEquiv ![x 0, x 1]) (finFunctionFinEquiv ![y 0, y 1]) *
        p.2 (finFunctionFinEquiv ![x 2, x 3]) (finFunctionFinEquiv ![y 2, y 3]) := by
  have hcover (i : Fin 4) : ∃ g, i ∈ Set.range (sitesA g) :=
    ⟨(Equiv.symm pairingA i).1, (Equiv.symm pairingA i).2, Equiv.apply_symm_apply pairingA i⟩
  have h := placed_product_apply_of_disjoint 2 sitesA
    (pairwise_disjoint_sites pairingA) ![p.1, p.2] x y
  rw [ite_eq_left (fun i hi => absurd (hcover i).choose_spec (hi _)), mul_one,
    Fin.prod_univ_two] at h
  have hread (z : Fin 4 → Fin 2) :
      z ∘ sitesA 0 = ![z 0, z 1] ∧ z ∘ sitesA 1 = ![z 2, z 3] := by
    constructor <;> funext a <;> fin_cases a <;> rfl
  simpa only [MagicMonotone.layerUnitaryA, List.ofFn_succ, List.ofFn_zero,
    List.reverse_cons, List.reverse_nil, List.prod_append, List.prod_singleton,
    List.prod_nil, one_mul, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hread x).1, (hread x).2, (hread y).1, (hread y).2] using h

-- The second sample reads the periodic pair as `(3,0)`, preserving its input order.
theorem layerUnitaryBEntries
    (p : Matrix.unitaryGroup (Fin 4) ℂ × Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin 4 → Fin 2) :
    MagicMonotone.layerUnitaryB p (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      p.1 (finFunctionFinEquiv ![x 1, x 2]) (finFunctionFinEquiv ![y 1, y 2]) *
        p.2 (finFunctionFinEquiv ![x 3, x 0]) (finFunctionFinEquiv ![y 3, y 0]) := by
  have hcover (i : Fin 4) : ∃ g, i ∈ Set.range (sitesB g) :=
    ⟨(Equiv.symm pairingB i).1, (Equiv.symm pairingB i).2, Equiv.apply_symm_apply pairingB i⟩
  have h := placed_product_apply_of_disjoint 2 sitesB
    (pairwise_disjoint_sites pairingB) ![p.1, p.2] x y
  rw [ite_eq_left (fun i hi => absurd (hcover i).choose_spec (hi _)), mul_one,
    Fin.prod_univ_two] at h
  have hread (z : Fin 4 → Fin 2) :
      z ∘ sitesB 0 = ![z 1, z 2] ∧ z ∘ sitesB 1 = ![z 3, z 0] := by
    constructor <;> funext a <;> fin_cases a <;> rfl
  simpa only [MagicMonotone.layerUnitaryB, List.ofFn_succ, List.ofFn_zero,
    List.reverse_cons, List.reverse_nil, List.prod_append, List.prod_singleton,
    List.prod_nil, one_mul, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hread x).1, (hread x).2, (hread y).1, (hread y).2] using h

-- Idempotence also holds for a partial matching above the local stable range.
theorem partialLayerIdempotent :
    circuitMoment 2 3 partialSites * circuitMoment 2 3 partialSites =
      circuitMoment 2 3 partialSites :=
  circuitMoment_mul_self_of_disjoint 2 partialSites partialDisjoint

-- Global averaging absorbs this partial layer on either side, even above its local range.
theorem partialGlobalAbsorption :
    circuitMoment 2 3 partialSites * (∫ U, vecActOn (k := 3) U ∂haarProb (2 ^ 3)) *
      circuitMoment 2 3 partialSites = ∫ U, vecActOn (k := 3) U ∂haarProb (2 ^ 3) := by
  rw [circuitMoment_mul_integral_vecActOn, integral_vecActOn_mul_circuitMoment]

end LeanHaarTest

/-- info: 'SchurWeyl.Circuits.integral_vecActOn_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.integral_vecActOn_circuit

/-- info: 'SchurWeyl.Circuits.localGate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.localGate_apply

/-- info: 'LeanHaarTest.aboveLocalDimensionIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanHaarTest.aboveLocalDimensionIdempotent

/-- info: 'SchurWeyl.integral_vecActOn_comp_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.integral_vecActOn_comp_adjoint

/-- info: 'MagicMonotone.twoLayerMoment_eq_circuitMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MagicMonotone.twoLayerMoment_eq_circuitMoment

/-- info: 'SchurWeyl.Circuits.circuitMoment_mul_self_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.circuitMoment_mul_self_of_disjoint

/-- info: 'SchurWeyl.Circuits.circuitMoment_mul_integral_vecActOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.circuitMoment_mul_integral_vecActOn

/-- info: 'SchurWeyl.Circuits.integral_vecActOn_mul_circuitMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SchurWeyl.Circuits.integral_vecActOn_mul_circuitMoment
