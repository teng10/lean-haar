import LeanHaar.Moment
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

-- Transfer and Choi matrices have different entries even for a one-qubit phase gate.
theorem transferChoiDistinctEntries :
    MatrixMap.toMatrix (MatrixMap.conj phaseGate.val) (0, 0) (1, 1) = 0 ∧
      (MatrixMap.conj phaseGate.val).choi_matrix (0, 0) (1, 1) = -Complex.I := by
  constructor
  · have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (0, 0))
      (transfer_matrixVec (MatrixMap.conj phaseGate.val) (Matrix.single 1 1 (1 : ℂ)))
    change (MatrixMap.toMatrix (MatrixMap.conj phaseGate.val) *ᵥ
      (fun p : Fin 2 × Fin 2 => Matrix.single 1 1 (1 : ℂ) p.1 p.2)) (0, 0) =
      (MatrixMap.conj phaseGate.val (Matrix.single 1 1 (1 : ℂ))) 0 0 at h
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.single_apply, MatrixMap.conj_apply, phaseGate, Matrix.mul_apply, Matrix.vecMul] using h
  · rw [choi_conj_matrixVec]
    simp [matrixVec_apply, phaseGate]

-- Physical gates act in listed order; the Heisenberg channel composes in reverse order.
theorem scheduleChronology {s n : ℕ} (q k : ℕ) (first second : Fin s ↪ Fin n) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    momentOp k ((Measure.pi (fun _ : Fin 2 => haarProb (q ^ s))).map
      (fun samples => localGate q second (samples 1) * localGate q first (samples 0))) =
      Φ first * Φ second := by
  simpa [List.ofFn_succ] using momentOp_circuit q k ![first, second]

-- Reversal holds without disjointness, including repeated or overlapping placements.
theorem twoGateDual {s n : ℕ} (q k : ℕ) (first second : Fin s ↪ Fin n) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (Φ first * Φ second).dual = Φ second * Φ first := by
  simpa [List.ofFn_succ] using dual_prod_momentOp q k ![first, second]

/-- The matrix channel interface recovers the Hilbert–Schmidt adjoint of every circuit. -/
theorem circuitTransferAdjoint {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (MatrixMap.toMatrix (List.ofFn fun i => Φ (sites i)).prod)).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (MatrixMap.toMatrix (List.ofFn fun i => Φ (sites i.rev)).prod) := by
  dsimp only
  ext x
  obtain ⟨X, rfl⟩ := matrixVec.surjective x
  rw [adjoint_transfer_matrixVec, dual_prod_momentOp, transfer_matrixVec]
  simp only [← momentOp_circuit, momentOp_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

-- Reusing one placement still samples two independent unitary variables.
theorem repeatedIndependentGate {d D k : ℕ}
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    momentOp k ((Measure.pi (fun _ : Fin 2 => haarProb d)).map
      (fun samples => (List.ofFn (fun i => J (samples i))).reverse.prod)) =
        momentOp k ((haarProb d).map J) := by
  rw [momentOp_pi k _ (fun _ : Fin 2 => (J : _ → _))
    (fun _ => (show Continuous J from J.continuous).measurable)]
  simpa [List.ofFn_succ] using momentOp_map_haar_idempotent (k := k) J

-- A one-qubit block in a three-qubit register admits the fifth moment.
private def singleSite : (Fin 1 ↪ Fin 3) where
  toFun _ := 1
  inj' _ _ _ := Subsingleton.elim _ _

theorem aboveLocalDimensionIdempotent :
    momentOp 5 ((haarProb 2).map (localGate 2 singleSite)) *
      momentOp 5 ((haarProb 2).map (localGate 2 singleSite)) =
        momentOp 5 ((haarProb 2).map (localGate 2 singleSite)) :=
  momentOp_map_haar_idempotent (k := 5) (localGate 2 singleSite)

theorem aboveLocalDimensionDual :
    (momentOp 5 ((haarProb 2).map (localGate 2 singleSite))).dual =
      momentOp 5 ((haarProb 2).map (localGate 2 singleSite)) :=
  dual_momentOp_map_haar (k := 5) (localGate 2 singleSite)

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
    let Φ := fun block : Fin 1 ↪ Fin 3 => momentOp 3 ((haarProb (2 ^ 1)).map (localGate 2 block))
    ¬ (3 ≤ 2 ^ 1) ∧ (∀ g, (2 : Fin 3) ∉ Set.range (partialSites g)) ∧
    (List.ofFn fun g => Φ (partialSites (Fin.revPerm g))).prod =
      (List.ofFn fun g => Φ (partialSites g)).prod ∧
      ((List.ofFn fun g => Φ (partialSites g)).prod).dual =
        (List.ofFn fun g => Φ (partialSites g)).prod :=
  ⟨by decide, by decide,
    prod_momentOp_comp_perm_of_disjoint 2 3 partialSites partialDisjoint Fin.revPerm,
    dual_prod_momentOp_of_disjoint 2 3 partialSites partialDisjoint⟩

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
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i => Φ (sites i)).prod X =
      ∫ samples,
        let W := (List.ofFn (fun g => localGate q (sites g) (samples g))).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => W.val)
        Vᴴ * X * V
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) :=
  prod_momentOp_apply q k sites X

-- The same independent ensemble is available directly at each matrix entry.
theorem circuitMatrixEntries {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n))
    (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ)
    (i j : Fin k → Fin (q ^ n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i => Φ (sites i)).prod X i j =
      ∫ samples,
        let W := (List.ofFn (fun g => localGate q (sites g) (samples g))).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => W.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  simpa only [Matrix.conjTranspose_piProd, Matrix.star_eq_conjTranspose] using
    prod_momentOp_apply_entry q k sites X i j

/-- `P[d] σ` is the matrix of the copy permutation `σ` on `k` copies of `ℂ^d`. -/
local notation:max "P[" d "] " σ:max =>
  (Matrix.permMatrixHom (Equiv.arrowCongr σ (Equiv.refl (Fin d))) : Matrix _ _ ℂ)

/-- `G[d, k]` is the Gram matrix of the vectorized copy-permutation matrices. -/
local notation:max "G[" d ", " k "]" =>
  Matrix.gram ℂ (fun σ : Equiv.Perm (Fin k) => matrixVec (P[d] σ))

-- Gram entries are evaluated by counting index functions: for `d = 5` and `k = 2` the
-- off-diagonal entry is `5`.
theorem gramEntryByCounting :
    G[5, 2] (Equiv.refl (Fin 2)) (Equiv.swap 0 1) = 5 := by
  rw [gram_permMatrix_eq_card]
  exact_mod_cast (by decide : Fintype.card {J : Fin 2 → Fin 5 //
    J ∘ (Equiv.refl (Fin 2)).symm = J ∘ (Equiv.swap (0 : Fin 2) 1).symm} = 5)

-- Distinct matchings leave six free binary coordinates, hence 64 fixed basis configurations.
theorem crossMatchingTrace :
    let P := fun g : Fin 4 → Equiv.Perm (Fin 2) =>
      Matrix.piProd fun j => (Matrix.permMatrixHom ((g j).arrowCongr (Equiv.refl (Fin 2))) :
        Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)
    ((P ![(1 : Equiv.Perm (Fin 2)), 1, Equiv.swap 0 1, Equiv.swap 0 1])ᴴ *
      P ![Equiv.swap 0 1, 1, 1, Equiv.swap 0 1]).trace = (64 : ℂ) := by
  dsimp only
  rw [Matrix.conjTranspose_piProd, ← Matrix.piProd_mul, Matrix.trace_piProd]
  let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 2) =>
    matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 2)))))
  have h (a b : Equiv.Perm (Fin 2)) :
      ((Matrix.permMatrixHom (a.arrowCongr (Equiv.refl (Fin 2))) :
        Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)ᴴ *
        Matrix.permMatrixHom (b.arrowCongr (Equiv.refl (Fin 2)))).trace =
        G a b := by
    dsimp only [G]
    rw [gram_permMatrix_eq_trace]
    congr 2
    simp only [Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix]
    rfl
  simp only [h, Fin.prod_univ_four]
  simp only [G, gram_permMatrix_eq_card]
  norm_num
  norm_cast

-- Three independent two-qubit gates depolarize every input on the six-qubit register.
theorem oneCopyMatching
    (X : Matrix (Fin 1 → Fin 64) (Fin 1 → Fin 64) ℂ) :
    let sites := fun g : Fin 3 => (Function.Embedding.sectR g (Fin 2)).trans
      (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).toEmbedding
    let Φ := fun block : Fin 2 ↪ Fin 6 => momentOp 1 ((haarProb (2 ^ 2)).map (localGate 2 block))
    (List.ofFn fun g => Φ (sites g)).prod X = (X.trace / 64) • 1 := by
  dsimp only
  rw [prod_momentOp_eq_weingarten_sum 2 (by decide)
    (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6), Fintype.sum_unique, Fintype.sum_unique]
  let G := Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 1) =>
    matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 4)))))
  have hinv : G⁻¹ (default : Equiv.Perm (Fin 1)) default = (1 / 4 : ℂ) := by
    dsimp only [G]
    rw [Matrix.inv_def, Matrix.det_unique, Matrix.adjugate_subsingleton, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv', gram_permMatrix_apply_self,
      pow_one]
    norm_num
  let restrict := fun (z : Fin 1 → Fin 64) (g : Fin 3) =>
    fun c => (finFunctionFinEquiv : (Fin 2 → Fin 2) ≃ Fin 4) (fun a =>
      (finFunctionFinEquiv : (Fin 6 → Fin 2) ≃ Fin 64).symm (z c) (finProdFinEquiv (g, a)))
  have hinj : Function.Injective restrict := by
    intro x y h
    funext c
    apply (finFunctionFinEquiv : (Fin 6 → Fin 2) ≃ Fin 64).symm.injective
    funext i
    obtain ⟨⟨g, a⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective i
    exact congrFun ((finFunctionFinEquiv : (Fin 2 → Fin 2) ≃ Fin 4).injective
      (congrFun (congrFun h g) c)) a
  let P := (Matrix.piProd fun _ : Fin 3 =>
    (Matrix.permMatrixHom ((default : Equiv.Perm (Fin 1)).arrowCongr
      (Equiv.refl (Fin 4))) : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℂ)).submatrix
        restrict restrict
  have hP : P = 1 := by
    dsimp only [P]
    have hperm : (Matrix.permMatrixHom ((default : Equiv.Perm (Fin 1)).arrowCongr
        (Equiv.refl (Fin 4))) : Matrix (Fin 1 → Fin 4) (Fin 1 → Fin 4) ℂ) = 1 := by
      change Matrix.permMatrixHom (1 : Equiv.Perm (Fin 1 → Fin 4)) = 1
      exact map_one _
    rw [hperm, Matrix.piProd_one, Matrix.submatrix_one restrict hinj]
  change ((∏ _ : Fin 3, G⁻¹ default default) *
    (Pᴴ * X).trace) • P = (X.trace / 64) • 1
  rw [hP]
  simp only [hinv, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Matrix.conjTranspose_one, Matrix.one_mul]
  norm_num [div_eq_mul_inv, mul_comm]

-- Idempotence holds for a partial matching above the local stable range.
theorem partialLayerIdempotent :
    let Φ := fun block : Fin 1 ↪ Fin 3 => momentOp 3 ((haarProb (2 ^ 1)).map (localGate 2 block))
    (List.ofFn fun i => Φ (partialSites i)).prod * (List.ofFn fun i => Φ (partialSites i)).prod =
      (List.ofFn fun i => Φ (partialSites i)).prod :=
  prod_momentOp_mul_self_of_disjoint 2 3 partialSites partialDisjoint

-- Global averaging absorbs this partial layer on either side.
theorem partialGlobalAbsorption :
    let Φ := fun block : Fin 1 ↪ Fin 3 => momentOp 3 ((haarProb (2 ^ 1)).map (localGate 2 block))
    (List.ofFn fun i => Φ (partialSites i)).prod * momentOp 3 (haarProb (2 ^ 3)) *
      (List.ofFn fun i => Φ (partialSites i)).prod = momentOp 3 (haarProb (2 ^ 3)) := by
  dsimp only
  rw [← momentOp_circuit, momentOp_mul_haar, momentOp_haar_mul]

-- Empty schedules act as identity at every register dimension and copy count.
theorem emptyCircuit {s n : ℕ} (q k : ℕ) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i : Fin 0 => Φ (Fin.elim0 i)).prod = 1 := by
  simp

-- Zero copies give the scalar identity channel for any schedule and register dimension.
theorem zeroCopyCircuit {s n length : ℕ} (q : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp 0 ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i => Φ (sites i)).prod = 1 := by
  dsimp only
  rw [← momentOp_circuit]
  ext X I J
  simp [momentOp_apply, Matrix.piProd, Matrix.mul_apply]
  exact congrArg₂ X (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The Heisenberg CP lower bound is equivalent to Choi positivity in the Schrödinger picture. -/
theorem circuitCPComparison {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) (ε : ℝ) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    ((List.ofFn fun i => Φ (sites i)).prod -
      ((1 - ε : ℝ) : ℂ) • momentOp k (haarProb (q ^ n))).IsCompletelyPositive ↔
      ((List.ofFn fun i => Φ (sites i.rev)).prod -
        ((1 - ε : ℝ) : ℂ) • momentOp k (haarProb (q ^ n))).choi_matrix.PosSemidef := by
  intro Φ
  let C := fun placements : Fin length → (Fin s ↪ Fin n) =>
    (List.ofFn fun i => Φ (placements i)).prod
  change (C sites - _).IsCompletelyPositive ↔ (C (fun i => sites i.rev) - _).choi_matrix.PosSemidef
  rw [← MatrixMap.choi_PSD_iff_CP_map]
  have hd :
      (C sites - ((1 - ε : ℝ) : ℂ) • momentOp k (haarProb (q ^ n))).dual =
        C (fun i => sites i.rev) -
          ((1 - ε : ℝ) : ℂ) • momentOp k (haarProb (q ^ n)) := by
    apply MatrixMap.dual_unique
    intro A B
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]
    rw [MatrixMap.Dual.trace_eq (C sites) A B,
      MatrixMap.Dual.trace_eq (momentOp k (haarProb (q ^ n))) A B,
      dual_prod_momentOp, dual_momentOp_haar]
  constructor
  · intro h
    simpa only [hd] using h.dual
  · intro h
    have h' := h.dual
    rw [← hd, MatrixMap.dual_dual] at h'
    exact h'

end LeanHaarTest

/-- info: 'SchurWeyl.Circuits.momentOp_circuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.momentOp_circuit

/-- info: 'SchurWeyl.Circuits.localGate_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.Circuits.localGate_apply

/-- info: 'LeanHaarTest.aboveLocalDimensionIdempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LeanHaarTest.aboveLocalDimensionIdempotent

/-- info: 'SchurWeyl.dual_momentOp_map_haar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SchurWeyl.dual_momentOp_map_haar

/--
info: 'SchurWeyl.Circuits.prod_momentOp_mul_self_of_disjoint' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SchurWeyl.Circuits.prod_momentOp_mul_self_of_disjoint

/--
info: 'LeanHaarTest.partialGlobalAbsorption' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms LeanHaarTest.partialGlobalAbsorption
