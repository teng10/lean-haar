/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Circuit
import LeanHaar.Circuits.SitePermutation
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Group.Idempotent

/-!
# Layers of gates on disjoint supports

Disjoint gates commute, and their independent Haar moment is unchanged by reordering.
These laws also apply to partial layers. A covering layer is specified by an equivalence
from gate/position pairs to register sites. Its moment entries factor over gates; when
`k ≤ q ^ s`, the Weingarten expansion uses one copy permutation per gate.
-/

noncomputable section
open MeasureTheory SchurWeyl InnerProductSpace
open scoped Matrix
namespace SchurWeyl.Circuits
variable {s n : ℕ}

/-- Gates on disjoint supports act independently on their ordered configurations,
and preserve every uncovered site. -/
theorem placed_product_apply_of_disjoint {m : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (x y : Fin n → Fin q) :
    (List.ofFn (fun g => placeUnitary q (sites g) (U g))).reverse.prod
        (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      (∏ g, U g (finFunctionFinEquiv (x ∘ sites g)) (finFunctionFinEquiv (y ∘ sites g))) *
        if (∀ i, (∀ g, i ∉ Set.range (sites g)) → x i = y i) then 1 else 0 := by
  classical
  induction m generalizing x y with
  | zero =>
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil,
      Matrix.UnitaryGroup.one_apply, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul]
    congr 1
    simp [funext_iff]
  | succ m ih =>
    have hdisj' : Pairwise fun g h : Fin m =>
        Disjoint (Set.range (sites g.succ)) (Set.range (sites h.succ)) :=
      fun g h hgh => hdisj ((Fin.succ_injective m).ne hgh)
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.UnitaryGroup.mul_apply, Matrix.mul_apply]
    rw [← (finFunctionFinEquiv : (Fin n → Fin q) ≃ Fin (q ^ n)).sum_comp
      (fun z => (List.ofFn (fun g : Fin m => placeUnitary q (sites g.succ) (U g.succ))).reverse.prod
        (finFunctionFinEquiv x) z * placeUnitary q (sites 0) (U 0) z (finFunctionFinEquiv y))]
    let z₀ : Fin n → Fin q := fun i => if i ∈ Set.range (sites 0) then x i else y i
    have hoff : ∀ (g : Fin m) {i : Fin n}, i ∈ Set.range (sites g.succ) →
        i ∉ Set.range (sites 0) :=
      fun g i hi => Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero g)) hi
    rw [Finset.sum_eq_single z₀]
    · have hread0 : finFunctionFinEquiv (z₀ ∘ sites 0) = finFunctionFinEquiv (x ∘ sites 0) := by
        congr 1
        funext a
        exact if_pos ⟨a, rfl⟩
      have hreadS : ∀ g : Fin m, finFunctionFinEquiv (z₀ ∘ sites g.succ) =
          finFunctionFinEquiv (y ∘ sites g.succ) := by
        intro g
        congr 1
        funext a
        exact if_neg (hoff g ⟨a, rfl⟩)
      have hP : ∀ i, i ∉ Set.range (sites 0) → z₀ i = y i :=
        fun i hi => if_neg hi
      have hT : (∀ i, (∀ g : Fin m, i ∉ Set.range (sites g.succ)) → x i = z₀ i) ↔
          (∀ i, (∀ g : Fin (m + 1), i ∉ Set.range (sites g)) → x i = y i) := by
        constructor
        · intro h i hi
          have := h i (fun g => hi g.succ)
          simpa only [z₀, if_neg (hi 0)] using this
        · intro h i hi
          dsimp only [z₀]
          split_ifs with h0
          · rfl
          · exact h i (fun g => Fin.cases h0 hi g)
      rw [ih (fun g => sites g.succ) hdisj' (fun g => U g.succ) x z₀,
        placeUnitary_apply, hread0, if_pos hP, mul_one, Fin.prod_univ_succ]
      simp only [hreadS, hT]
      ring
    · intro z _ hz
      rw [ih (fun g => sites g.succ) hdisj' (fun g => U g.succ) x z, placeUnitary_apply]
      by_cases hP : ∀ i, i ∉ Set.range (sites 0) → z i = y i
      · by_cases hT : ∀ i, (∀ g : Fin m, i ∉ Set.range (sites g.succ)) → x i = z i
        · exfalso
          apply hz
          funext i
          dsimp only [z₀]
          split_ifs with h0
          · exact (hT i (fun g hi => hoff g hi h0)).symm
          · exact hP i h0
        · rw [if_neg hT, mul_zero, zero_mul]
      · rw [if_neg hP, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Relabelling disjoint gate occurrences leaves their sampled product unchanged. -/
theorem placed_product_comp_perm_of_disjoint {m : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (e : Equiv.Perm (Fin m)) :
    (List.ofFn (fun g => placeUnitary q (sites (e g)) (U (e g)))).reverse.prod =
      (List.ofFn (fun g => placeUnitary q (sites g) (U g))).reverse.prod := by
  have hdisj' : Pairwise fun g h =>
      Disjoint (Set.range (sites (e g))) (Set.range (sites (e h))) :=
    fun g h hgh => hdisj (e.injective.ne hgh)
  apply Subtype.ext
  ext i j
  obtain ⟨x, rfl⟩ := (finFunctionFinEquiv : (Fin n → Fin q) ≃ Fin (q ^ n)).surjective i
  obtain ⟨y, rfl⟩ := (finFunctionFinEquiv : (Fin n → Fin q) ≃ Fin (q ^ n)).surjective j
  rw [placed_product_apply_of_disjoint q _ hdisj', placed_product_apply_of_disjoint q _ hdisj,
    Equiv.prod_comp e (fun g => U g (finFunctionFinEquiv (x ∘ sites g))
      (finFunctionFinEquiv (y ∘ sites g)))]
  congr 1
  refine if_congr (forall_congr' fun i => imp_congr_left ?_) rfl rfl
  exact ⟨fun h g => by simpa using h (e.symm g), fun h g => h (e g)⟩

/-- Gates on disjoint supports commute. -/
theorem placeUnitary_commute_of_disjoint (q : ℕ) (sites₁ sites₂ : Fin s ↪ Fin n)
    (h : Disjoint (Set.range sites₁) (Set.range sites₂))
    (U V : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) :
    Commute (placeUnitary q sites₁ U) (placeUnitary q sites₂ V) := by
  have hdisj : Pairwise fun g h : Fin 2 =>
      Disjoint (Set.range (![sites₁, sites₂] g)) (Set.range (![sites₁, sites₂] h)) := by
    intro g h' hgh
    fin_cases g <;> fin_cases h' <;> first | exact absurd rfl hgh | exact h | exact h.symm
  have key := placed_product_comp_perm_of_disjoint q ![sites₁, sites₂] hdisj ![U, V]
    (Equiv.swap 0 1)
  simpa [Commute, SemiconjBy, List.ofFn_succ] using key


/-- Reordering independent Haar gates on disjoint supports does not change the moment. -/
theorem circuitMoment_comp_perm_of_disjoint {m k : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (e : Equiv.Perm (Fin m)) :
    circuitMoment q k (fun g => sites (e g)) = circuitMoment q k sites := by
  rw [← integral_vecActOn_circuit, ← integral_vecActOn_circuit]
  have hmp := (measurePreserving_piCongrLeft
    (fun _ : Fin m => haarProb (q ^ s)) e.symm).integral_comp'
      (fun U => vecActOn (k := k)
        (List.ofFn (fun g => placeUnitary q (sites (e g)) (U g))).reverse.prod)
  calc
    _ = ∫ U, vecActOn (k := k)
        (List.ofFn (fun g => placeUnitary q (sites (e g)) (U (e g)))).reverse.prod
        ∂Measure.pi (fun _ : Fin m => haarProb (q ^ s)) := by
      simpa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using hmp.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U =>
      congrArg (vecActOn (k := k)) (placed_product_comp_perm_of_disjoint q sites hdisj U e))

/-- A layer of Haar gates on disjoint supports is self-adjoint, including partial layers. -/
theorem circuitMoment_adjoint_of_disjoint {m k : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h))) :
    (circuitMoment q k sites).adjoint = circuitMoment q k sites := by
  rw [circuitMoment_adjoint]
  exact circuitMoment_comp_perm_of_disjoint q sites hdisj Fin.revPerm

/-- A layer of independent Haar gates on disjoint supports is idempotent,
including partial layers and the empty layer. -/
theorem circuitMoment_mul_self_of_disjoint {s n m k : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h))) :
    circuitMoment q k sites * circuitMoment q k sites = circuitMoment q k sites := by
  induction m with
  | zero => simp [circuitMoment]
  | succ m ih =>
    have hdisj' : Pairwise fun g h : Fin m =>
        Disjoint (Set.range (sites g.succ)) (Set.range (sites h.succ)) :=
      fun g h hgh => hdisj ((Fin.succ_injective m).ne hgh)
    let A := ∫ U, vecActOn (k := k) (placeUnitary q (sites 0) U) ∂haarProb (q ^ s)
    have hstep : circuitMoment q k sites = circuitMoment q k (fun i => sites i.succ) * A := by
      simp only [circuitMoment, List.ofFn_succ, List.reverse_cons,
        List.prod_append, List.prod_singleton, A]
    have ha : A.adjoint = A := integral_vecActOn_comp_adjoint (placeUnitary q (sites 0))
    have hcomm : Commute (circuitMoment q k (fun i => sites i.succ)) A := by
      have hself := circuitMoment_adjoint_of_disjoint (k := k) q sites hdisj
      rw [hstep, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ha,
        circuitMoment_adjoint_of_disjoint q _ hdisj'] at hself
      exact hself.symm
    rw [hstep]
    exact IsIdempotentElem.mul_of_commute hcomm (ih _ hdisj')
      ((vecActOn.comp (placeUnitary q (sites 0))).integral_mul_self_eq (haarProb (q ^ s)))

variable {m k : ℕ}

/-! ### Covering layers -/

/-- An equivalence from gate/position pairs gives disjoint gate supports. -/
theorem pairwise_disjoint_sites (e : Fin m × Fin s ≃ Fin n) :
    Pairwise fun g h => Disjoint
      (Set.range ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding))
      (Set.range ((Function.Embedding.sectR h (Fin s)).trans e.toEmbedding)) := by
  intro g h hgh
  rw [Set.disjoint_left]
  rintro i ⟨a, rfl⟩ ⟨b, hb⟩
  exact hgh (congrArg Prod.fst (e.injective hb.symm))

/-- A covering layer has no complementary delta factor. -/
private theorem placed_product_entry_of_equiv (q : ℕ) (e : Fin m × Fin s ≃ Fin n)
    (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (x y : Fin (q ^ n)) :
    (List.ofFn (fun g => placeUnitary q
      ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) (U g))).reverse.prod x y =
      ∏ g, U g
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm x (e (g, a))))
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm y (e (g, a)))) := by
  have h := placed_product_apply_of_disjoint q _ (pairwise_disjoint_sites e) U
    (finFunctionFinEquiv.symm x) (finFunctionFinEquiv.symm y)
  have hcover : ∀ i : Fin n,
      (∀ g, i ∉ Set.range ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)) →
      finFunctionFinEquiv.symm x i = finFunctionFinEquiv.symm y i := by
    intro i hi
    exact (hi (e.symm i).1 ⟨(e.symm i).2, e.apply_symm_apply i⟩).elim
  simpa only [Equiv.apply_symm_apply, if_pos hcover, mul_one] using h

/-- Replicated conjugation of a covering layer factorizes over its gates. -/
private theorem vecActOn_placed_product_single_apply (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ)
    (p r : (Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    vecActOn (k := k) (List.ofFn (fun g => placeUnitary q
      ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) (U g))).reverse.prod
      (EuclideanSpace.single r 1) p =
      ∏ g, vecActOn (k := k) (U g)
        (EuclideanSpace.single (restrict r.1 g, restrict r.2 g) 1)
        (restrict p.1 g, restrict p.2 g) := by
  dsimp only
  simp only [vecActOn_single_apply, placed_product_entry_of_equiv,
    Finset.prod_mul_distrib, ← star_prod]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun c g =>
    U g (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (p.2 c) (e (g, a))))
      (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (r.2 c) (e (g, a)))))]

/-- A covering layer's site-permutation ket factorizes into the gates' permutation kets. -/
private theorem endVec_sitePerm_equiv (q : ℕ) (e : Fin m × Fin s ≃ Fin n)
    (σ : Fin m → Equiv.Perm (Fin k))
    (p : (Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    endVec (sitePerm q (fun i => σ (e.symm i).1)) p =
      ∏ g, endVec (permOp (q ^ s) (σ g)) (restrict p.1 g, restrict p.2 g) := by
  classical
  dsimp only
  simp only [endVec_sitePerm_apply, endVec_permOp_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h g
    funext c
    apply congrArg finFunctionFinEquiv
    funext a
    simpa only [Equiv.symm_apply_apply] using h (e (g, a)) c
  · intro h i c
    have hread := congrFun (h (e.symm i).1) c
    have := congrFun (finFunctionFinEquiv.injective hread) (e.symm i).2
    simpa only [e.apply_symm_apply, Function.comp_apply] using this


/-- The entries of a covering-layer moment factor over its independent gates.
This does not require the stable-range hypothesis. -/
private theorem circuitMoment_single_apply_of_equiv (q : ℕ) (e : Fin m × Fin s ≃ Fin n)
    (p r : (Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    circuitMoment q k (fun g => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding)
      (EuclideanSpace.single r 1) p =
      ∏ g, (∫ U, vecActOn (k := k) U ∂haarProb (q ^ s))
        (EuclideanSpace.single (restrict r.1 g, restrict r.2 g) 1)
        (restrict p.1 g, restrict p.2 g) := by
  dsimp only
  rw [← integral_vecActOn_circuit,
    ContinuousLinearMap.integral_apply (integrable_vecActOn_circuit q k _),
    eval_integral_piLp (fun i =>
      ((integrable_vecActOn_circuit q k _).apply_continuousLinearMap _).eval_piLp i)]
  simp only [vecActOn_placed_product_single_apply]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun g (V : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) =>
      vecActOn (k := k) V (EuclideanSpace.single
        (fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (r.1 c) (e (g, a))),
         fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (r.2 c) (e (g, a)))) 1)
        (fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (p.1 c) (e (g, a))),
         fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (p.2 c) (e (g, a)))))]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [ContinuousLinearMap.integral_apply integrable_vecActOn,
    eval_integral_piLp (fun i => (integrable_vecActOn.apply_continuousLinearMap _).eval_piLp i)]

private theorem momentOperator_ext {d k : ℕ}
    {S T : EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d))}
    (h : ∀ p r, S (EuclideanSpace.single r 1) p = T (EuclideanSpace.single r 1) p) : S = T := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun r => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe]
  ext p
  exact h p r

private theorem rankOne_single_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : EuclideanSpace ℂ ι) (p r : ι) :
    rankOne ℂ x y (EuclideanSpace.single r 1) p = x p * star (y r) := by
  rw [rankOne_apply, EuclideanSpace.inner_single_right]
  simp [mul_comm]

/-! ### The stable-range Weingarten formula -/

/-- Independent Haar gates on a partition of the register average to a Weingarten
sum of rank-one operators on site-permutation kets, one copy permutation per gate. -/
theorem circuitMoment_eq_weingarten_sum (q : ℕ) (hk : k ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) :
    circuitMoment q k (fun g => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) =
      ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
        (∏ g, (weingartenGram (q ^ s) k)⁻¹ (σ g) (π g)) •
          rankOne ℂ (endVec (sitePerm q (fun i => σ (e.symm i).1)))
            (endVec (sitePerm q (fun i => π (e.symm i).1))) := by
  apply momentOperator_ext
  intro p r
  rw [circuitMoment_single_apply_of_equiv q e]
  simp only [integral_vecActOn_eq_weingarten_sum hk, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, rankOne_single_apply, endVec_sitePerm_equiv q e]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, star_prod]

end SchurWeyl.Circuits
