/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.Circuit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Layers of gates on disjoint supports

Disjoint gates commute, and their independent Haar channel is unchanged by reordering.
These laws also apply to partial layers. A covering layer is specified by an equivalence
from gate/position pairs to register sites. Its channel entries factor over gates, and its
copy permutations factor over sites for every copy number. When `k ≤ q ^ s`, the
Weingarten expansion uses one copy permutation per gate.

Periodic brickwork specializes covering layers to the alternating pairings
`ringPairs`. Its `brickworkMoment` is their product, with an independent Haar
sample for each gate occurrence and the first physical layer leftmost.
-/

noncomputable section
open MeasureTheory SchurWeyl
open scoped Matrix
namespace SchurWeyl.Circuits
variable {s n : ℕ}

/-- Gates on disjoint supports act independently on their ordered configurations,
and preserve every uncovered site. -/
theorem placed_product_apply_of_disjoint {m : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (x y : Fin n → Fin q) :
    (List.ofFn (fun g => localGate q (sites g) (U g))).reverse.prod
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
      (fun z => (List.ofFn (fun g : Fin m => localGate q (sites g.succ) (U g.succ))).reverse.prod
        (finFunctionFinEquiv x) z * localGate q (sites 0) (U 0) z (finFunctionFinEquiv y))]
    let z₀ : Fin n → Fin q := fun i => if i ∈ Set.range (sites 0) then x i else y i
    have hoff : ∀ (g : Fin m) {i : Fin n}, i ∈ Set.range (sites g.succ) →
        i ∉ Set.range (sites 0) :=
      fun g i hi => Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero g)) hi
    rw [Finset.sum_eq_single z₀]
    · have hread0 : finFunctionFinEquiv (z₀ ∘ sites 0) = finFunctionFinEquiv (x ∘ sites 0) := by
        congr 1
        funext a
        exact ite_eq_left ⟨a, rfl⟩
      have hreadS : ∀ g : Fin m, finFunctionFinEquiv (z₀ ∘ sites g.succ) =
          finFunctionFinEquiv (y ∘ sites g.succ) := by
        intro g
        congr 1
        funext a
        exact ite_eq_right (hoff g ⟨a, rfl⟩)
      have hP : ∀ i, i ∉ Set.range (sites 0) → z₀ i = y i :=
        fun i hi => ite_eq_right hi
      have hT : (∀ i, (∀ g : Fin m, i ∉ Set.range (sites g.succ)) → x i = z₀ i) ↔
          (∀ i, (∀ g : Fin (m + 1), i ∉ Set.range (sites g)) → x i = y i) := by
        constructor
        · intro h i hi
          have := h i (fun g => hi g.succ)
          simpa only [z₀, ite_eq_right (hi 0)] using this
        · intro h i hi
          dsimp only [z₀]
          split_ifs with h0
          · rfl
          · exact h i (fun g => Fin.cases h0 hi g)
      rw [ih (fun g => sites g.succ) hdisj' (fun g => U g.succ) x z₀,
        localGate_apply, hread0, ite_eq_left hP, mul_one, Fin.prod_univ_succ]
      simp only [hreadS, hT]
      ring
    · intro z _ hz
      rw [ih (fun g => sites g.succ) hdisj' (fun g => U g.succ) x z, localGate_apply]
      by_cases hP : ∀ i, i ∉ Set.range (sites 0) → z i = y i
      · by_cases hT : ∀ i, (∀ g : Fin m, i ∉ Set.range (sites g.succ)) → x i = z i
        · exfalso
          apply hz
          funext i
          dsimp only [z₀]
          split_ifs with h0
          · exact (hT i (fun g hi => hoff g hi h0)).symm
          · exact hP i h0
        · rw [ite_eq_right hT, mul_zero, zero_mul]
      · rw [ite_eq_right hP, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Relabelling disjoint gate occurrences leaves their sampled product unchanged. -/
theorem placed_product_comp_perm_of_disjoint {m : ℕ} (q : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) (e : Equiv.Perm (Fin m)) :
    (List.ofFn (fun g => localGate q (sites (e g)) (U (e g)))).reverse.prod =
      (List.ofFn (fun g => localGate q (sites g) (U g))).reverse.prod := by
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
theorem localGate_commute_of_disjoint (q : ℕ) (sites₁ sites₂ : Fin s ↪ Fin n)
    (h : Disjoint (Set.range sites₁) (Set.range sites₂))
    (U V : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) :
    Commute (localGate q sites₁ U) (localGate q sites₂ V) := by
  have hdisj : Pairwise fun g h : Fin 2 =>
      Disjoint (Set.range (![sites₁, sites₂] g)) (Set.range (![sites₁, sites₂] h)) := by
    intro g h' hgh
    fin_cases g <;> fin_cases h' <;> first | exact absurd rfl hgh | exact h | exact h.symm
  have key := placed_product_comp_perm_of_disjoint q ![sites₁, sites₂] hdisj ![U, V]
    (Equiv.swap 0 1)
  simpa [Commute, SemiconjBy, List.ofFn_succ] using key


/-- Reordering independent Haar gates on disjoint supports does not change the channel. -/
theorem prod_momentOp_comp_perm_of_disjoint {m : ℕ} (q k : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h)))
    (e : Equiv.Perm (Fin m)) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun g => Φ (sites (e g))).prod = (List.ofFn fun g => Φ (sites g)).prod := by
  dsimp only
  ext X I J
  rw [prod_momentOp_apply_entry, prod_momentOp_apply_entry]
  simp only [Matrix.conjTranspose_piProd]
  simp only [← Matrix.star_eq_conjTranspose]
  let F (U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ) : ℂ :=
    ((Matrix.piProd fun _ : Fin k => star U.val) * X *
      Matrix.piProd (fun _ : Fin k => U.val)) I J
  change (∫ U, F (List.ofFn (fun g => localGate q (sites (e g)) (U g))).reverse.prod
      ∂Measure.pi (fun _ : Fin m => haarProb (q ^ s))) =
    ∫ U, F (List.ofFn (fun g => localGate q (sites g) (U g))).reverse.prod
      ∂Measure.pi (fun _ : Fin m => haarProb (q ^ s))
  have hmp := (measurePreserving_piCongrLeft
    (fun _ : Fin m => haarProb (q ^ s)) e.symm).integral_comp'
      (fun U => F (List.ofFn (fun g => localGate q (sites (e g)) (U g))).reverse.prod)
  calc
    _ = ∫ U, F (List.ofFn (fun g => localGate q (sites (e g)) (U (e g)))).reverse.prod
        ∂Measure.pi (fun _ : Fin m => haarProb (q ^ s)) := by
      simpa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using hmp.symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U =>
      congrArg F (placed_product_comp_perm_of_disjoint q sites hdisj U e))

/-- A disjoint Haar layer equals its trace dual, including partial and empty layers. -/
theorem dual_prod_momentOp_of_disjoint {m : ℕ} (q k : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h))) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    MatrixMap.dual (List.ofFn fun i => Φ (sites i)).prod =
      (List.ofFn fun i => Φ (sites i)).prod := by
  dsimp only
  rw [dual_prod_momentOp]
  exact prod_momentOp_comp_perm_of_disjoint q k sites hdisj Fin.revPerm

/-- A layer of independent Haar gates on disjoint supports is idempotent,
including partial layers and the empty layer. -/
theorem prod_momentOp_mul_self_of_disjoint {s n m : ℕ} (q k : ℕ)
    (sites : Fin m → (Fin s ↪ Fin n))
    (hdisj : Pairwise fun g h => Disjoint (Set.range (sites g)) (Set.range (sites h))) :
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    (List.ofFn fun i => Φ (sites i)).prod * (List.ofFn fun i => Φ (sites i)).prod =
      (List.ofFn fun i => Φ (sites i)).prod := by
  dsimp only
  induction m with
  | zero => simp
  | succ m ih =>
    have hdisj' : Pairwise fun g h : Fin m =>
        Disjoint (Set.range (sites g.succ)) (Set.range (sites h.succ)) :=
      fun g h hgh => hdisj ((Fin.succ_injective m).ne hgh)
    let A := momentOp k ((haarProb (q ^ s)).map (localGate q (sites 0)))
    let B := (List.ofFn fun i =>
      momentOp k ((haarProb (q ^ s)).map (localGate q (sites i.succ)))).prod
    have hstep : (List.ofFn fun i =>
        momentOp k ((haarProb (q ^ s)).map (localGate q (sites i)))).prod = A * B := by
      simp only [List.ofFn_succ, List.prod_cons, A, B]
    have hcomm : Commute A B := by
      apply Commute.list_prod_right
      intro Ψ hΨ
      obtain ⟨g, rfl⟩ := List.mem_ofFn.mp hΨ
      have h2 : Pairwise fun a b : Fin 2 =>
          Disjoint (Set.range (![sites 0, sites g.succ] a))
            (Set.range (![sites 0, sites g.succ] b)) := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hab
          | exact hdisj (Fin.succ_ne_zero g).symm
          | exact hdisj (Fin.succ_ne_zero g)
      have h := prod_momentOp_comp_perm_of_disjoint q k
        ![sites 0, sites g.succ] h2 (Equiv.swap 0 1)
      simpa [Commute, SemiconjBy, List.ofFn_succ, A] using h.symm
    rw [hstep]
    exact IsIdempotentElem.mul_of_commute hcomm
      (momentOp_map_haar_idempotent k (localGate q (sites 0))) (ih _ hdisj')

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
    (List.ofFn (fun g => localGate q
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
  simp only [Equiv.apply_symm_apply, ite_eq_left hcover, mul_one] at h
  exact h

/-- A matrix unit probes the two replicated gate entries in a conjugation channel. -/
private theorem piProd_conj_single_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (I J R S : Fin k → Fin d) :
    ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) *
        Matrix.single R S (1 : ℂ) * Matrix.piProd (fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)))
        I J = star (∏ c, U (R c) (I c)) * ∏ c, U (S c) (J c) := by
  simp [Matrix.mul_apply, Matrix.single, Matrix.piProd, star_prod, ite_and]

/-- Replicated conjugation of a covering layer factorizes over its gates. -/
private theorem conjugation_placed_product_single_apply (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (U : Fin m → Matrix.unitaryGroup (Fin (q ^ s)) ℂ)
    (I J R S : Fin k → Fin (q ^ n)) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let V := (List.ofFn (fun g => localGate q
      ((Function.Embedding.sectR g (Fin s)).trans e.toEmbedding) (U g))).reverse.prod
    ((Matrix.piProd fun _ : Fin k => star (V : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ)) *
        Matrix.single R S (1 : ℂ) *
        Matrix.piProd (fun _ : Fin k => (V : Matrix (Fin (q ^ n)) (Fin (q ^ n)) ℂ))) I J =
      ∏ g, ((Matrix.piProd fun _ : Fin k => star (U g : Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ)) *
        Matrix.single (restrict R g) (restrict S g) (1 : ℂ) *
        Matrix.piProd (fun _ : Fin k => (U g : Matrix (Fin (q ^ s)) (Fin (q ^ s)) ℂ)))
          (restrict I g) (restrict J g) := by
  dsimp only
  simp only [piProd_conj_single_apply, placed_product_entry_of_equiv,
    Finset.prod_mul_distrib, ← star_prod]
  rw [Finset.prod_comm, Finset.prod_comm (f := fun c g =>
    U g (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (S c) (e (g, a))))
      (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (J c) (e (g, a)))))]

/-- Covering-layer channel entries factor over independent gates, for every copy number. -/
private theorem prod_momentOp_single_apply_of_equiv (q : ℕ) (e : Fin m × Fin s ≃ Fin n)
    (I J R S : Fin k → Fin (q ^ n)) :
    let sites := fun g => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    (List.ofFn fun g => Φ (sites g)).prod (Matrix.single R S (1 : ℂ)) I J =
      ∏ g, momentOp k (haarProb (q ^ s))
        (Matrix.single (restrict R g) (restrict S g) (1 : ℂ)) (restrict I g) (restrict J g) := by
  dsimp only
  rw [prod_momentOp_apply_entry]
  simp only [Matrix.conjTranspose_piProd]
  simp only [← Matrix.star_eq_conjTranspose, conjugation_placed_product_single_apply,
    piProd_conj_single_apply]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun g (V : Matrix.unitaryGroup (Fin (q ^ s)) ℂ) =>
      star (∏ c, V
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (R c) (e (g, a))))
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (I c) (e (g, a))))) *
      ∏ c, V
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (S c) (e (g, a))))
        (finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (J c) (e (g, a)))))]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [momentOp_apply]
  simp only [piProd_conj_single_apply]

/-! ### Copy permutations of a covering layer -/

/-- A covering layer's gate copy permutations factor over register sites:
`P_e(σ) = ⊗ⱼ P(σ (e.symm j).1)` after regrouping copies by site via `E`.
This coordinate identity holds for every copy number, without a stable-range assumption. -/
theorem layerPerm_eq_sitePiProd {m s n k : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (σ : Fin m → Equiv.Perm (Fin k)) :
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let E := (Equiv.arrowCongr (Equiv.refl (Fin k))
      (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q))).trans
        (Equiv.piComm fun _ : Fin k => fun _ : Fin n => Fin q)
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin k → Fin (q ^ s)) (Fin k → Fin (q ^ s)) ℂ)).submatrix restrict restrict =
      (Matrix.piProd fun j : Fin n => (Matrix.permMatrixHom
        ((σ (e.symm j).1).arrowCongr (Equiv.refl (Fin q))) :
          Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ)).submatrix E E := by
  classical
  intro restrict E
  have hp {d : ℕ} (π : Equiv.Perm (Fin k)) (I J : Fin k → Fin d) :
      (Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d))) :
        Matrix _ _ ℂ) I J = if I = J ∘ π.symm then 1 else 0 := by
    exact matrixVec_permMatrix_apply π (I, J)
  ext I J
  simp only [Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply, hp,
    Fintype.prod_boole]
  congr 1
  apply propext
  simp only [funext_iff, restrict, Function.comp_apply, Equiv.apply_eq_iff_eq]
  constructor
  · intro h j c
    have := h (e.symm j).1 c (e.symm j).2
    simpa [E, Equiv.arrowCongr, Function.swap] using this
  · intro h g c a
    have := h (e (g, a)) c
    simpa [E, Equiv.arrowCongr, Function.swap] using this

/-! ### The stable-range Weingarten formula -/

/-- `P[d] σ` is the matrix of the copy permutation `σ` on `k` copies of `ℂ^d`. -/
local notation:max "P[" d "] " σ:max =>
  (Matrix.permMatrixHom (Equiv.arrowCongr σ (Equiv.refl (Fin d))) : Matrix _ _ ℂ)

/-- `G[d, k]` is the Gram matrix of the vectorized copy-permutation matrices. -/
local notation:max "G[" d ", " k "]" =>
  Matrix.gram ℂ (fun σ : Equiv.Perm (Fin k) => matrixVec (P[d] σ))

/-- Independent Haar gates on a partition of the register: the layer channel
`C = (List.ofFn fun g => Φ (sites g)).prod` satisfies
`C(X) = ∑σ,π (∏g G⁻¹[σg,πg]) Tr(Pπ† X) Pσ`, with one copy permutation per gate.
Here `P σ` is the tensor product of the gate copy-permutation matrices, read in
register coordinates by `restrict`. This is a formula for arbitrary input matrices,
including entangled operators. -/
theorem prod_momentOp_eq_weingarten_sum (q : ℕ) (hk : k ≤ q ^ s)
    (e : Fin m × Fin s ≃ Fin n) (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ) :
    let sites := fun g => (Function.Embedding.sectR g (Fin s)).trans e.toEmbedding
    let Φ := fun block : Fin s ↪ Fin n => momentOp k ((haarProb (q ^ s)).map (localGate q block))
    let restrict := fun (z : Fin k → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := fun σ : Fin m → Equiv.Perm (Fin k) =>
      (Matrix.piProd fun g => (Matrix.permMatrixHom
        ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
          Matrix (Fin k → Fin (q ^ s)) (Fin k → Fin (q ^ s)) ℂ)).submatrix restrict restrict
    (List.ofFn fun g => Φ (sites g)).prod X =
      ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
        ((∏ g, (G[q ^ s, k])⁻¹ (σ g) (π g)) *
          ((P π)ᴴ * X).trace) •
            P σ := by
  intro sites Φ restrict P
  let C := (List.ofFn fun g => Φ (sites g)).prod
  change C X = _
  have hsingle (R S : Fin k → Fin (q ^ n)) :
      C (Matrix.single R S (1 : ℂ)) =
        ∑ σ : Fin m → Equiv.Perm (Fin k), ∑ π : Fin m → Equiv.Perm (Fin k),
          ((∏ g, (G[q ^ s, k])⁻¹ (σ g) (π g)) *
            ((P π)ᴴ * Matrix.single R S (1 : ℂ)).trace) •
              P σ := by
    have hstar (π : Equiv.Perm (Fin k)) :
        (Matrix.permMatrixHom ((π⁻¹).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
          Matrix (Fin k → Fin (q ^ s)) (Fin k → Fin (q ^ s)) ℂ) =
          (Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin (q ^ s)))))ᴴ := by
      simp only [Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix]
      rfl
    ext I J
    rw [prod_momentOp_single_apply_of_equiv q e]
    simp only [momentOp_haar_eq_sum hk, hstar, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, smul_eq_mul,
      Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Matrix.conjTranspose_apply,
      P, restrict, Matrix.submatrix_apply, Matrix.piProd, Matrix.of_apply]
    simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, star_prod]
  -- Extending from matrix units uses only linearity, not the particular Gram coefficients.
  generalize (G[q ^ s, k])⁻¹ = W at hsingle ⊢
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB =>
    simp only [map_add, Matrix.trace_add, mul_add, add_smul,
      Finset.sum_add_distrib, hA, hB]
  | h_std_basis R S c =>
    rw [show Matrix.single R S c = c • Matrix.single R S (1 : ℂ) by simp, map_smul, hsingle]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.smul_sum, smul_smul,
      mul_left_comm]

/-! ### Periodic brickwork circuits -/

/-- The ordered pairs in matching layer `t`, starting with the unshifted matching:
`ringPairs m t (g, j) = (2g + j + (t mod 2)) mod 2m`. Gate `g` acts on the ordered sites
`(2g, 2g + 1)` for even `t` and `(2g + 1, (2g + 2) mod 2m)` for odd `t`. -/
def ringPairs (m t : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) :=
  ((finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans
    (finCongr (Nat.mul_comm m 2))).trans ((finRotate (2 * m)) ^ (t % 2))

@[simp] theorem ringPairs_two_mul (m t : ℕ) : ringPairs m (2 * t) = ringPairs m 0 := by
  simp [ringPairs]

@[simp] theorem ringPairs_two_mul_add_one (m t : ℕ) :
    ringPairs m (2 * t + 1) = ringPairs m 1 := by simp [ringPairs]

-- The embedding of one pair is an ordinary restriction of the covering equivalence.
local notation "matching(" m ", " t ")" => (fun g : Fin m =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2))
    (Equiv.toEmbedding (ringPairs m t)))

/-- The full `k`-copy moment of a periodic circuit with `depth` matching layers: the
product of the layer moments, first physical layer leftmost. Each layer moment is the
product of the per-gate Haar moments `Φ` over its pairs. Explicitly, on `k` copies of
`(ℂ^q)^{⊗2m}` it is `L₀ ∘ ⋯ ∘ L_{depth-1}` with `L_t = Φ_{t,0} ∘ ⋯ ∘ Φ_{t,m-1}`, where
`Φ_{t,g} X = ∫ U, (W⊗k)† X W⊗k ∂haarProb (q ^ 2)` and `W = localGate q b U` places `U`
on the ordered pair `b = (ringPairs m t (g, 0), ringPairs m t (g, 1))`. -/
def brickworkMoment (q k m depth : ℕ) :
    MatrixMap (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ :=
  let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
    momentOp k ((haarProb (q ^ 2)).map (localGate q block))
  (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod

/-- The brickwork moment is the moment of the single circuit that lists every gate
occurrence, layer by layer in physical order. -/
theorem brickworkMoment_eq_prod_momentOp (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    brickworkMoment q k m depth = (List.ofFn fun i => Φ (sites i)).prod := by
  intro Φ sites
  have hget (L : List (Fin 2 ↪ Fin (2 * m))) :
      (List.ofFn fun i => Φ (L.get i)).prod = (L.map Φ).prod := by
    conv_rhs => rw [← List.ofFn_get L, List.map_ofFn]
    rfl
  rw [hget, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
  simp only [brickworkMoment, List.map_ofFn, Function.comp_def, Φ]

/-- Scalar matrix entries of the physical product-Haar ensemble, for every input matrix. -/
theorem brickworkChannel_entry (q k m depth : ℕ)
    (X : Matrix (Fin k → Fin (q ^ (2 * m))) (Fin k → Fin (q ^ (2 * m))) ℂ)
    (i j : Fin k → Fin (q ^ (2 * m))) :
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    brickworkMoment q k m depth X i j =
      ∫ samples,
        let U := (List.ofFn fun a => localGate q (sites a) (samples a)).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => U.val)
        (Vᴴ * X * V) i j
        ∂Measure.pi (fun _ => haarProb (q ^ 2)) := by
  intro sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact prod_momentOp_apply_entry q k sites X i j

/-- Independent sampled gates give the compositional brickwork moment. -/
theorem momentOp_brickwork (q k m depth : ℕ) :
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    momentOp k ((Measure.pi (fun _ => haarProb (q ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      brickworkMoment q k m depth := by
  intro sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact momentOp_circuit q k sites

@[simp] theorem brickworkMoment_zero (q k m : ℕ) : brickworkMoment q k m 0 = 1 := by
  simp [brickworkMoment]

/-- Evaluate the circuit by composing its successive matching-layer moments. In the
Heisenberg picture the first physical layer is the leftmost factor. -/
theorem brickworkMoment_layers (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m depth =
      (List.ofFn fun t : Fin depth => (List.ofFn fun g => Φ (matching(m, t.val) g)).prod).prod :=
  rfl

/-- The trace dual of the brickwork moment is the circuit with the reversed gate list. -/
theorem brickworkMoment_dual (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    let sites := (List.ofFn fun t : Fin depth => List.ofFn matching(m, t.val)).flatten.get
    (brickworkMoment q k m depth).dual = (List.ofFn fun i => Φ (sites i.rev)).prod := by
  intro Φ sites
  rw [brickworkMoment_eq_prod_momentOp]
  exact dual_prod_momentOp q k sites

/-- A depth-two circuit: the unshifted matching acts first, so its Heisenberg
moment is the left factor. -/
theorem brickworkMoment_two (q k m : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m 2 =
      (List.ofFn fun g => Φ (matching(m, 0) g)).prod *
        (List.ofFn fun g => Φ (matching(m, 1) g)).prod := by
  dsimp only
  rw [brickworkMoment_layers]
  simp [List.ofFn_succ]

/-- Adding one later matching layer composes its Heisenberg moment on the right. -/
theorem brickworkMoment_succ (q k m depth : ℕ) :
    let Φ := fun block : Fin 2 ↪ Fin (2 * m) =>
      momentOp k ((haarProb (q ^ 2)).map (localGate q block))
    brickworkMoment q k m (depth + 1) =
      brickworkMoment q k m depth * (List.ofFn fun g => Φ (matching(m, depth) g)).prod := by
  dsimp only
  rw [brickworkMoment_layers, List.ofFn_succ', brickworkMoment_layers]
  simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.val_last,
    Fin.val_castSucc]

end SchurWeyl.Circuits
