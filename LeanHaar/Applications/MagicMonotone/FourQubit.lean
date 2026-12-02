/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Applications.MagicMonotone.StabilizerPurity
import LeanHaar.Circuits.Layer
import LeanHaar.Moments.k4Moment
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Fourth moments of two brickwork layers on four qubits

Layer A acts on `(0,1)` and `(2,3)`, followed physically by layer B on `(1,2)`
and `(3,0)`. The corresponding Heisenberg channel is `A * B`: B acts first
on its observable argument. Gate placements, layer channels and permutation
matrices are local bindings of the shared circuit and matrix interfaces.

The final theorem evaluates the expected stabilizer purity of `|0000⟩` after
these four independent Haar gates as `27401 / 120050`.
-/

noncomputable section
open MeasureTheory SchurWeyl SchurWeyl.Circuits
open scoped BigOperators Matrix
namespace MagicMonotone

/-- The fourth moment of A followed by B, expanded using the verified two-qubit
Weingarten coefficients. The formula holds for every matrix on four copies of
the register. The trace between the two permutation matrices contracts the layers. -/
theorem fourQubit_twoLayer_moment
    (X : Matrix (Fin 4 → Fin (2 ^ 4)) (Fin 4 → Fin (2 ^ 4)) ℂ) :
    let eA : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let eB := eA.trans (finRotate 4)
    let sites := fun (e : Fin 2 × Fin 2 ≃ Fin 4) (g : Fin 2) =>
      (Function.Embedding.sectR g (Fin 2)).trans e.toEmbedding
    let Φ := fun block : Fin 2 ↪ Fin 4 =>
      momentOp 4 ((haarProb (2 ^ 2)).map (localGate 2 block))
    let restrict := fun (e : Fin 2 × Fin 2 ≃ Fin 4)
      (z : Fin 4 → Fin (2 ^ 4)) (g : Fin 2) =>
        fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := fun (e : Fin 2 × Fin 2 ≃ Fin 4) (σ : Fin 2 → Equiv.Perm (Fin 4)) =>
      (Matrix.piProd fun g => (Matrix.permMatrixHom
        ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
          Matrix (Fin 4 → Fin (2 ^ 2)) (Fin 4 → Fin (2 ^ 2)) ℂ)).submatrix (restrict e) (restrict e)
    let w := fun σ π : Fin 2 → Equiv.Perm (Fin 4) =>
      K4.wgVal 4 ((σ 0)⁻¹ * π 0) * K4.wgVal 4 ((σ 1)⁻¹ * π 1)
    (List.ofFn fun g => Φ (sites eA g)).prod
      ((List.ofFn fun g => Φ (sites eB g)).prod X) =
      ∑ γ : Fin 2 → Equiv.Perm (Fin 4), ∑ τ : Fin 2 → Equiv.Perm (Fin 4),
        ∑ σ : Fin 2 → Equiv.Perm (Fin 4), ∑ π : Fin 2 → Equiv.Perm (Fin 4),
          (w σ π * w γ τ * ((P eA π)ᴴ * P eB γ).trace *
            ((P eB τ)ᴴ * X).trace) • P eA σ := by
  intro eA eB sites Φ restrict P w
  have hLayer (e : Fin 2 × Fin 2 ≃ Fin 4)
      (Y : Matrix (Fin 4 → Fin (2 ^ 4)) (Fin 4 → Fin (2 ^ 4)) ℂ) :
      (List.ofFn fun g => Φ (sites e g)).prod Y =
        ∑ σ : Fin 2 → Equiv.Perm (Fin 4), ∑ π : Fin 2 → Equiv.Perm (Fin 4),
          (w σ π * ((P e π)ᴴ * Y).trace) • P e σ := by
    have hG (σ π : Equiv.Perm (Fin 4)) :
        (Matrix.gram ℂ (fun σ : Equiv.Perm (Fin 4) =>
          matrixVec (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin (2 ^ 2)))))))⁻¹ σ π =
            K4.wgVal 4 (σ⁻¹ * π) := K4.inv_gram_permMatrix_four 4 (by decide) σ π
    simpa only [hG, Fin.prod_univ_two] using
      prod_momentOp_eq_weingarten_sum (k := 4) 2 (by decide) e Y
  rw [hLayer eB X]
  simp only [map_sum, map_smul]
  simp_rw [hLayer eA]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun π _ => ?_
  congr 1
  ring

/-- The manuscript's stabilizer-purity expectation for four independent Haar gates,
with A followed by B physically. The initial state is `|0000⟩⟨0000|`; the four-copy
Pauli observable is bound locally. This identifies the scalar expectation with
current LeanHaar channels, without asserting an entropy or a convergence rate. -/
theorem fourQubit_integral_stabilizerPurity :
    let ρ₀ : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ := Matrix.single 0 0 1
    let P := fun a : Fin 4 → (Fin 1 ⊕ Fin 3) =>
      (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    let Q := (2 ^ 4 : ℂ)⁻¹ • ∑ a, Matrix.piProd fun _ : Fin 4 => P a
    let eA : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let eB := eA.trans (finRotate 4)
    let sitesA := fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans eA.toEmbedding
    let sitesB := fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans eB.toEmbedding
    let sites := Fin.append sitesA sitesB
    let U := fun samples : Fin 4 → Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ =>
      (List.ofFn fun i => localGate 2 (sites i) (samples i)).reverse.prod
    let Φ := fun block : Fin 2 ↪ Fin 4 =>
      momentOp 4 ((haarProb (2 ^ 2)).map (localGate 2 block))
    ((∫ samples,
      stabilizerPurity ((U samples : Matrix _ _ ℂ) * ρ₀ *
        (U samples : Matrix _ _ ℂ)ᴴ)
      ∂Measure.pi (fun _ : Fin 4 => haarProb (2 ^ 2)) : ℝ) : ℂ) =
      ((Matrix.piProd fun _ : Fin 4 => ρ₀) *
        (List.ofFn fun g => Φ (sitesA g)).prod
          ((List.ofFn fun g => Φ (sitesB g)).prod Q)).trace := by
  intro ρ₀ P Q eA eB sitesA sitesB sites U Φ
  have hρ : ρ₀.IsHermitian := by
    simp [ρ₀, Matrix.IsHermitian, Matrix.conjTranspose_single]
  have hU : Continuous U := by
    simpa only [U, List.map_reverse, List.map_ofFn, Function.comp_def, id_eq] using
      (continuous_list_prod (List.ofFn (id : Fin 4 → Fin 4)).reverse
        (fun i _ => (show Continuous (localGate 2 (sites i)) from
          (localGate 2 (sites i)).continuous).comp (continuous_apply i)))
  have hf : Continuous fun V : Matrix.unitaryGroup (Fin (2 ^ 4)) ℂ =>
      stabilizerPurity ((V : Matrix _ _ ℂ) * ρ₀ * (V : Matrix _ _ ℂ)ᴴ) := by
    apply (continuous_stabilizerPurity 4).comp
    fun_prop
  have h := integral_stabilizerPurity
    ((Measure.pi (fun _ : Fin 4 => haarProb (2 ^ 2))).map U) ρ₀ hρ
  dsimp only at h
  rw [integral_map_of_stronglyMeasurable hU.measurable hf.stronglyMeasurable] at h
  change _ = ((Matrix.piProd fun _ : Fin 4 => ρ₀) *
    momentOp 4 ((Measure.pi (fun _ : Fin 4 => haarProb (2 ^ 2))).map
      (fun samples => (List.ofFn fun i => localGate 2 (sites i) (samples i)).reverse.prod)) Q).trace at h
  rw [momentOp_circuit 2 4 sites, prod_momentOp_append 2 4 sitesA sitesB] at h
  simpa only [Module.End.mul_apply] using h

/-! ### Trace contractions -/

private theorem layerPerm_eq_sitePiProd {m s n k : ℕ} (q : ℕ)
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


private theorem fourQubit_layerPerm_overlap (π γ : Fin 2 → Equiv.Perm (Fin 4)) :
    let eA : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let eB := eA.trans (finRotate 4)
    let restrict := fun (e : Fin 2 × Fin 2 ≃ Fin 4)
      (z : Fin 4 → Fin (2 ^ 4)) (g : Fin 2) =>
        fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := fun (e : Fin 2 × Fin 2 ≃ Fin 4) (σ : Fin 2 → Equiv.Perm (Fin 4)) =>
      (Matrix.piProd fun g => (Matrix.permMatrixHom
        ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
          Matrix (Fin 4 → Fin (2 ^ 2)) (Fin 4 → Fin (2 ^ 2)) ℂ)).submatrix
            (restrict e) (restrict e)
    ((P eA π)ᴴ * P eB γ).trace =
      ∏ i : Fin 2, ∏ j : Fin 2, (2 : ℂ) ^ (((π i)⁻¹ * γ j).partition.parts.card) := by
  intro eA eB restrict P
  rw [show P eA π = _ from layerPerm_eq_sitePiProd 2 eA π,
    show P eB γ = _ from layerPerm_eq_sitePiProd 2 eB γ]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix,
    Matrix.conjTranspose_piProd, ← Matrix.piProd_mul, Matrix.trace_piProd]
  have htrace (a b : Equiv.Perm (Fin 4)) :
      (((Matrix.permMatrixHom (a.arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ)ᴴ) *
        Matrix.permMatrixHom (b.arrowCongr (Equiv.refl (Fin 2)))).trace =
          (2 : ℂ) ^ ((a⁻¹ * b).partition.parts.card) := by
    rw [← inner_matrixVec_matrixVec, ← Matrix.gram_apply]
    exact K4.gram_permMatrix_four 2 a b
  simp_rw [htrace]
  let f := fun i j : Fin 2 => (2 : ℂ) ^ (((π i)⁻¹ * γ j).partition.parts.card)
  change (∏ j : Fin 4, f (eA.symm j).1 (eB.symm j).1) = ∏ i, ∏ j, f i j
  simp only [Fin.prod_univ_four, Fin.prod_univ_two]
  change f 0 1 * f 0 0 * f 1 0 * f 1 1 = f 0 0 * f 0 1 * (f 1 0 * f 1 1)
  ring


/-! ### Initial-state and Pauli traces -/

private theorem piProd_copy_site_transpose {q n k : ℕ}
    (A : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    let E := (Equiv.arrowCongr (Equiv.refl (Fin k))
      (finFunctionFinEquiv.symm : Fin (q ^ n) ≃ (Fin n → Fin q))).trans
        (Equiv.piComm fun _ : Fin k => fun _ : Fin n => Fin q)
    (Matrix.piProd fun _ : Fin k =>
      (Matrix.piProd A).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm) =
      (Matrix.piProd fun j => Matrix.piProd fun _ : Fin k => A j).submatrix E E := by
  intro E
  ext I J
  change (∏ c, ∏ j, A j (finFunctionFinEquiv.symm (I c) j)
    (finFunctionFinEquiv.symm (J c) j)) =
    ∏ j, ∏ c, A j (finFunctionFinEquiv.symm (I c) j)
      (finFunctionFinEquiv.symm (J c) j)
  exact Finset.prod_comm

private theorem piProd_single_zero {n k : ℕ} [NeZero n] :
    (Matrix.piProd fun _ : Fin k => Matrix.single 0 0 (1 : ℂ) :
      Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ) = Matrix.single 0 0 1 := by
  classical
  ext I J
  simp only [Matrix.piProd, Matrix.of_apply, Matrix.single_apply, Fintype.prod_boole]
  congr 1
  simp [funext_iff, forall_and]

private theorem fourQubit_initial_cap (e : Fin 2 × Fin 2 ≃ Fin 4)
    (σ : Fin 2 → Equiv.Perm (Fin 4)) :
    let restrict := fun (z : Fin 4 → Fin (2 ^ 4)) (g : Fin 2) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
        Matrix (Fin 4 → Fin (2 ^ 2)) (Fin 4 → Fin (2 ^ 2)) ℂ)).submatrix restrict restrict
    ((Matrix.piProd fun _ : Fin 4 =>
      (Matrix.single 0 0 (1 : ℂ) : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)) * P).trace = 1 := by
  intro restrict P
  rw [piProd_single_zero, Matrix.trace_single_mul, one_smul]
  change (∏ g, (Matrix.permMatrixHom
    ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) : Matrix _ _ ℂ)
      (restrict 0 g) (restrict 0 g)) = 1
  apply Finset.prod_eq_one
  intro g _
  rw [show (Matrix.permMatrixHom ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
      Matrix _ _ ℂ) (restrict 0 g) (restrict 0 g) =
      if restrict 0 g = restrict 0 g ∘ (σ g).symm then 1 else 0 from
        matrixVec_permMatrix_apply (σ g) (restrict 0 g, restrict 0 g)]
  exact ite_eq_left (by funext c; rfl)

private theorem trace_copyPerm_conj (A : Matrix (Fin 2) (Fin 2) ℂ)
    (σ g : Equiv.Perm (Fin 4)) :
    let P := fun π : Equiv.Perm (Fin 4) =>
      (Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ)
    (P (g * σ * g⁻¹) * Matrix.piProd (fun _ : Fin 4 => A)).trace =
      (P σ * Matrix.piProd (fun _ : Fin 4 => A)).trace := by
  intro P
  have hmul (a b : Equiv.Perm (Fin 4)) : P (a * b) = P a * P b := by
    dsimp only [P]
    rw [← map_mul]
    congr 1
  have hone : P 1 = 1 := by
    change Matrix.permMatrixHom (1 : Equiv.Perm (Fin 4 → Fin 2)) = 1
    exact map_one _
  have hcomm : P g * Matrix.piProd (fun _ : Fin 4 => A) =
      Matrix.piProd (fun _ : Fin 4 => A) * P g := (permMatrix_commute_piProd g A).eq
  rw [hmul, hmul, Matrix.mul_assoc (P g), Matrix.mul_assoc (P g),
    Matrix.trace_mul_comm (P g)]
  simp only [Matrix.mul_assoc]
  rw [← hcomm, ← Matrix.mul_assoc (P g⁻¹), ← hmul, inv_mul_cancel, hone,
    Matrix.one_mul]

private theorem trace_copyPerm_piProd_sum (σ : Equiv.Perm (Fin 4))
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ((Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ) *
      Matrix.piProd (fun _ : Fin 4 => A)).trace =
      ∑ i : Fin 16, ∏ c : Fin 4,
        A (finFunctionFinEquiv.symm i (σ c)) (finFunctionFinEquiv.symm i c) := by
  change Matrix.trace ((((σ.arrowCongr (Equiv.refl (Fin 2)))⁻¹).toPEquiv.toMatrix :
    Matrix (Fin 4 → Fin 2) (Fin 4 → Fin 2) ℂ) * Matrix.piProd (fun _ : Fin 4 => A)) = _
  rw [PEquiv.toMatrix_toPEquiv_mul]
  change (∑ I : Fin 4 → Fin 2, ∏ c : Fin 4, A (I (σ c)) (I c)) = _
  exact (finFunctionFinEquiv.symm.sum_comp _).symm

private theorem pauli_cap_reps :
    let reps : Fin 5 → Equiv.Perm (Fin 4) :=
      ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3]
    ∀ j, (∑ a : Fin 1 ⊕ Fin 3,
      ((Matrix.permMatrixHom ((reps j).arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ) *
        Matrix.piProd (fun _ : Fin 4 => PauliMatrix.pauliMatrix a)).trace) =
          (![16, 8, 16, 4, 8] : Fin 5 → ℂ) j := by
  intro reps j
  simp only [trace_copyPerm_piProd_sum]
  fin_cases j <;>
    norm_num [reps, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Equiv.swap_apply_def, PauliMatrix.pauliMatrix, finFunctionFinEquiv]

private theorem pauli_copy_cap (σ : Equiv.Perm (Fin 4)) :
    let f := fun σ : Equiv.Perm (Fin 4) =>
      ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (8 : ℤ)
        else if σ.cycleType = {3} then 4 else 16) : ℂ)
    (∑ a : Fin 1 ⊕ Fin 3,
      ((Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ) *
        Matrix.piProd (fun _ : Fin 4 => PauliMatrix.pauliMatrix a)).trace) = f σ := by
  intro f
  let reps : Fin 5 → Equiv.Perm (Fin 4) :=
    ![1, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 2 3,
      Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3]
  have hex : ∀ π : Equiv.Perm (Fin 4), ∃ j g, π = g * reps j * g⁻¹ := by decide
  obtain ⟨j, g, rfl⟩ := hex σ
  simp only [trace_copyPerm_conj, f, Equiv.Perm.cycleType_conj]
  rw [pauli_cap_reps]
  have hct : ∀ j, (reps j).cycleType =
      (![{}, {2}, {2, 2}, {3}, {4}] : Fin 5 → Multiset ℕ) j := by decide
  rw [hct]
  fin_cases j <;> norm_num
  all_goals
    simp only [show (2 ::ₘ ({2} : Multiset ℕ)) ≠ {4} from by decide,
    show (2 ::ₘ ({2} : Multiset ℕ)) ≠ {2} from by decide,
    show (2 ::ₘ ({2} : Multiset ℕ)) ≠ {3} from by decide, or_self, ↓reduceIte]

private theorem pauli_copy_cap_adjoint (σ : Equiv.Perm (Fin 4)) :
    let f := fun σ : Equiv.Perm (Fin 4) =>
      ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (8 : ℤ)
        else if σ.cycleType = {3} then 4 else 16) : ℂ)
    (∑ a : Fin 1 ⊕ Fin 3,
      ((Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ)ᴴ *
        Matrix.piProd (fun _ : Fin 4 => PauliMatrix.pauliMatrix a)).trace) = f σ := by
  intro f
  have hstar : (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin 2))) :
      Matrix _ _ ℂ)ᴴ = Matrix.permMatrixHom ((σ⁻¹).arrowCongr (Equiv.refl (Fin 2))) := by
    simp only [Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix]
    rfl
  rw [hstar, pauli_copy_cap]
  simp only [f, Equiv.Perm.cycleType_inv]

private theorem trace_layerPerm_product {m s n : ℕ} (q : ℕ)
    (e : Fin m × Fin s ≃ Fin n) (σ : Fin m → Equiv.Perm (Fin 4))
    (A : Fin n → Matrix (Fin q) (Fin q) ℂ) :
    let restrict := fun (z : Fin 4 → Fin (q ^ n)) (g : Fin m) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (q ^ s)))) :
        Matrix (Fin 4 → Fin (q ^ s)) (Fin 4 → Fin (q ^ s)) ℂ)).submatrix restrict restrict
    (Pᴴ * Matrix.piProd (fun _ : Fin 4 =>
      (Matrix.piProd A).submatrix finFunctionFinEquiv.symm finFunctionFinEquiv.symm)).trace =
      ∏ j : Fin n, ((Matrix.permMatrixHom
        ((σ (e.symm j).1).arrowCongr (Equiv.refl (Fin q))) : Matrix _ _ ℂ)ᴴ *
          Matrix.piProd (fun _ : Fin 4 => A j)).trace := by
  intro restrict P
  rw [show P = _ from layerPerm_eq_sitePiProd q e σ, piProd_copy_site_transpose A]
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.trace_submatrix,
    Matrix.conjTranspose_piProd, ← Matrix.piProd_mul, Matrix.trace_piProd]

private theorem fourQubit_pauli_cap (e : Fin 2 × Fin 2 ≃ Fin 4)
    (τ : Fin 2 → Equiv.Perm (Fin 4)) :
    let restrict := fun (z : Fin 4 → Fin (2 ^ 4)) (g : Fin 2) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
    let P := (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((τ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
        Matrix (Fin 4 → Fin (2 ^ 2)) (Fin 4 → Fin (2 ^ 2)) ℂ)).submatrix restrict restrict
    let Q := (2 ^ 4 : ℂ)⁻¹ • ∑ a : Fin 4 → (Fin 1 ⊕ Fin 3), Matrix.piProd fun _ : Fin 4 =>
      (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    let f := fun σ : Equiv.Perm (Fin 4) =>
      ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (8 : ℤ)
        else if σ.cycleType = {3} then 4 else 16) : ℂ)
    (Pᴴ * Q).trace = (1 / 16 : ℂ) * f (τ 0) ^ 2 * f (τ 1) ^ 2 := by
  intro restrict P Q f
  simp only [Q, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  have hcap (a : Fin 4 → (Fin 1 ⊕ Fin 3)) :
      (Pᴴ * Matrix.piProd (fun _ : Fin 4 =>
        (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
          finFunctionFinEquiv.symm finFunctionFinEquiv.symm)).trace =
        ∏ j : Fin 4, ((Matrix.permMatrixHom
          ((τ (e.symm j).1).arrowCongr (Equiv.refl (Fin 2))) : Matrix _ _ ℂ)ᴴ *
            Matrix.piProd (fun _ : Fin 4 => PauliMatrix.pauliMatrix (a j))).trace :=
    trace_layerPerm_product 2 e τ _
  simp_rw [hcap]
  rw [← Fintype.prod_sum (fun (j : Fin 4) (a : Fin 1 ⊕ Fin 3) =>
    ((Matrix.permMatrixHom ((τ (e.symm j).1).arrowCongr (Equiv.refl (Fin 2))) :
      Matrix _ _ ℂ)ᴴ * Matrix.piProd (fun _ : Fin 4 => PauliMatrix.pauliMatrix a)).trace)]
  simp_rw [pauli_copy_cap_adjoint]
  change (2 ^ 4 : ℂ)⁻¹ * (∏ j : Fin 4, f (τ (e.symm j).1)) = _
  rw [← e.prod_comp (fun j => f (τ (e.symm j).1))]
  simp only [Equiv.symm_apply_apply, Fintype.prod_prod_type, Fin.prod_univ_two]
  norm_num
  ring


/-! ### Exact coefficient arithmetic

The columns below are indexed by cycle type (fixed points omitted).
All finite certificates use kernel reduction with the default proof limits.

| Cycle type | `20160 Wg₄` | Pauli trace sum | `7h` | Gram convolution |
|---|---:|---:|---:|---:|
| identity | 134 | 16 | 10 | 840 |
| (2) | -48 | 8 | -4 | 672 |
| (2,2) | 22 | 16 | 10 | 552 |
| (3) | 29 | 4 | 3 | 588 |
| (4) | -20 | 8 | -4 | 528 |

Here `h(σ) = ∑τ Wg₄(σ⁻¹τ) f(τ)²`, where `f` is the Pauli trace sum.
 -/

section ScalarArithmetic

local notation "hNum" => (fun σ : Equiv.Perm (Fin 4) =>
  ite (Equiv.Perm.cycleType σ = {4} ∨ Equiv.Perm.cycleType σ = {2}) (-4 : ℤ)
    (ite (Equiv.Perm.cycleType σ = {3}) 3 10))

local notation "overlap" => (fun σ : Equiv.Perm (Fin 4) =>
  ite (Equiv.Perm.cycleType σ = {4}) (528 : ℤ)
    (ite (Equiv.Perm.cycleType σ = {3}) 588
      (ite (Equiv.Perm.cycleType σ = {2,2}) 552 (ite (Equiv.Perm.cycleType σ = {2}) 672 840))))

local notation "wgNum" => (fun σ : Equiv.Perm (Fin 4) =>
  ite (Equiv.Perm.cycleType σ = {4}) (-20 : ℤ)
    (ite (Equiv.Perm.cycleType σ = {3}) 29
      (ite (Equiv.Perm.cycleType σ = {2,2}) 22 (ite (Equiv.Perm.cycleType σ = {2}) (-48) 134))))

local notation "cap" => (fun σ : Equiv.Perm (Fin 4) =>
  ite (Equiv.Perm.cycleType σ = {4} ∨ Equiv.Perm.cycleType σ = {2}) (8 : ℤ)
    (ite (Equiv.Perm.cycleType σ = {3}) 4 16))

local notation "rowNum" => (fun σ : Equiv.Perm (Fin 4) =>
  ite (Equiv.Perm.cycleType σ = {4} ∨ Equiv.Perm.cycleType σ = {2}) (-23316480 : ℤ)
    (ite (Equiv.Perm.cycleType σ = {3}) 15926976 69661440))

private theorem weighted_cap_all (σ : Equiv.Perm (Fin 4)) :
    (∑ τ : Equiv.Perm (Fin 4), wgNum (σ⁻¹ * τ) * cap τ ^ 2) =
      2880 * hNum σ := by
  fin_cases σ <;> decide

private theorem overlap_all (σ : Equiv.Perm (Fin 4)) :
    (∑ τ : Equiv.Perm (Fin 4), (2 : ℤ) ^ τ.partition.parts.card *
      2 ^ (τ⁻¹ * σ).partition.parts.card) = overlap σ := by
  fin_cases σ <;> decide

private theorem double_sum_row (σ : Equiv.Perm (Fin 4)) :
    (∑ τ : Equiv.Perm (Fin 4), overlap (σ⁻¹ * τ) ^ 2 * hNum σ * hNum τ) = rowNum σ := by
  fin_cases σ <;> decide

private theorem double_sum_integer :
    (∑ σ : Equiv.Perm (Fin 4), ∑ τ : Equiv.Perm (Fin 4),
      overlap (σ⁻¹ * τ) ^ 2 * hNum σ * hNum τ) = 126263808 := by
  simp_rw [double_sum_row]
  decide

private theorem wg_four_int (σ : Equiv.Perm (Fin 4)) :
    SchurWeyl.K4.wgVal 4 σ = (wgNum σ : ℂ) / 20160 := by
  simp only [SchurWeyl.K4.wgVal]
  split_ifs <;> norm_num

private theorem weighted_cap_complex (σ : Equiv.Perm (Fin 4)) :
    (∑ τ : Equiv.Perm (Fin 4), SchurWeyl.K4.wgVal 4 (σ⁻¹ * τ) * (cap τ : ℂ) ^ 2) =
      (hNum σ : ℂ) / 7 := by
  simp_rw [wg_four_int, div_mul_eq_mul_div, ← Finset.sum_div]
  have h : (∑ τ : Equiv.Perm (Fin 4), (wgNum (σ⁻¹ * τ) : ℂ) * (cap τ : ℂ) ^ 2) =
      2880 * (hNum σ : ℂ) := by exact_mod_cast weighted_cap_all σ
  rw [h]
  ring

private theorem wg_column_int (π : Equiv.Perm (Fin 4)) :
    (∑ σ : Equiv.Perm (Fin 4), wgNum (σ⁻¹ * π)) = 24 := by
  fin_cases π <;> decide

private theorem wg_column_complex (π : Equiv.Perm (Fin 4)) :
    (∑ σ : Equiv.Perm (Fin 4), SchurWeyl.K4.wgVal 4 (σ⁻¹ * π)) = 1 / 840 := by
  simp_rw [wg_four_int, ← Finset.sum_div]
  have h : (∑ σ : Equiv.Perm (Fin 4), (wgNum (σ⁻¹ * π) : ℂ)) = 24 := by
    exact_mod_cast wg_column_int π
  rw [h]
  norm_num

private theorem fourQubit_scalar_table :
    (∑ a : Equiv.Perm (Fin 4), ∑ b : Equiv.Perm (Fin 4),
      (overlap (a⁻¹ * b) : ℂ) ^ 2 * ((hNum a : ℂ) / 7) * ((hNum b : ℂ) / 7)) /
        (16 * 840 ^ 2) = (27401 : ℂ) / 120050 := by
  have h : (∑ a : Equiv.Perm (Fin 4), ∑ b : Equiv.Perm (Fin 4),
      (overlap (a⁻¹ * b) : ℂ) ^ 2 * (hNum a : ℂ) * (hNum b : ℂ)) = 126263808 := by
    exact_mod_cast double_sum_integer
  have hc (x y z : ℂ) : x * (y / 7) * (z / 7) = (x * y * z) / 49 := by ring
  simp_rw [hc, ← Finset.sum_div]
  rw [h]
  norm_num

end ScalarArithmetic


/-! ### Evaluation of the two-layer expectation -/

private theorem sum_finTwo_mul {G : Type*} [Fintype G] (f g : G → ℂ) :
    (∑ x : Fin 2 → G, f (x 0) * g (x 1)) = (∑ x, f x) * ∑ x, g x := by
  classical
  calc
    _ = ∑ x : G × G, f x.1 * g x.2 :=
      Fintype.sum_equiv (finTwoArrowEquiv G) _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

/-- Contract the two independent gate labels separately before evaluating the
remaining pair of permutation labels. -/
private theorem fourQubit_contract_sum {G : Type*} [Fintype G]
    (W K : G → G → ℂ) (f h : G → ℂ) (H : G → G → ℂ) (c r : ℂ)
    (hW : ∀ b, ∑ a, W a b = r)
    (hf : ∀ a, ∑ b, W a b * f b ^ 2 = h a)
    (hK : ∀ a b, ∑ x, K x a * K x b = H a b) :
    (∑ γ : Fin 2 → G, ∑ τ : Fin 2 → G,
      ∑ σ : Fin 2 → G, ∑ π : Fin 2 → G,
        (W (σ 0) (π 0) * W (σ 1) (π 1)) *
        (W (γ 0) (τ 0) * W (γ 1) (τ 1)) *
        (K (π 0) (γ 0) * K (π 0) (γ 1) *
          K (π 1) (γ 0) * K (π 1) (γ 1)) *
        (c * f (τ 0) ^ 2 * f (τ 1) ^ 2)) =
      c * r ^ 2 * ∑ γ : Fin 2 → G,
        H (γ 0) (γ 1) ^ 2 * h (γ 0) * h (γ 1) := by
  classical
  have hpairW (π : Fin 2 → G) :
      (∑ σ : Fin 2 → G, W (σ 0) (π 0) * W (σ 1) (π 1)) = r ^ 2 := by
    rw [sum_finTwo_mul (fun a => W a (π 0)) (fun a => W a (π 1)), hW, hW, pow_two]
  have hpairK (γ : Fin 2 → G) :
      (∑ π : Fin 2 → G, K (π 0) (γ 0) * K (π 0) (γ 1) *
        K (π 1) (γ 0) * K (π 1) (γ 1)) = H (γ 0) (γ 1) ^ 2 := by
    calc
      _ = ∑ π : Fin 2 → G,
          (K (π 0) (γ 0) * K (π 0) (γ 1)) *
          (K (π 1) (γ 0) * K (π 1) (γ 1)) := by
        apply Finset.sum_congr rfl
        intro π _
        ring
      _ = _ := by
        rw [sum_finTwo_mul (fun a => K a (γ 0) * K a (γ 1))
          (fun a => K a (γ 0) * K a (γ 1)), hK, pow_two]
  have hpairF (γ : Fin 2 → G) :
      (∑ τ : Fin 2 → G, (W (γ 0) (τ 0) * W (γ 1) (τ 1)) *
        (c * f (τ 0) ^ 2 * f (τ 1) ^ 2)) = c * h (γ 0) * h (γ 1) := by
    calc
      _ = c * ∑ τ : Fin 2 → G,
          (W (γ 0) (τ 0) * f (τ 0) ^ 2) *
          (W (γ 1) (τ 1) * f (τ 1) ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro τ _
        ring
      _ = _ := by
        rw [sum_finTwo_mul (fun b => W (γ 0) b * f b ^ 2)
          (fun b => W (γ 1) b * f b ^ 2), hf, hf]
        ring
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ _
  calc
    _ = ∑ τ : Fin 2 → G, r ^ 2 * H (γ 0) (γ 1) ^ 2 *
        ((W (γ 0) (τ 0) * W (γ 1) (τ 1)) *
          (c * f (τ 0) ^ 2 * f (τ 1) ^ 2)) := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.sum_comm]
      calc
        _ = (∑ π : Fin 2 → G, K (π 0) (γ 0) * K (π 0) (γ 1) *
            K (π 1) (γ 0) * K (π 1) (γ 1)) *
            (r ^ 2 * (W (γ 0) (τ 0) * W (γ 1) (τ 1)) *
              (c * f (τ 0) ^ 2 * f (τ 1) ^ 2)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro π _
          rw [← hpairW π, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          ring
        _ = _ := by rw [hpairK]; ring
    _ = _ := by rw [← Finset.mul_sum, hpairF]; ring

private theorem fourQubit_shifted_overlap (H : Equiv.Perm (Fin 4) → ℂ)
    (hH : ∀ b, (∑ a : Equiv.Perm (Fin 4), (2 : ℂ) ^ a.partition.parts.card *
      2 ^ (a⁻¹ * b).partition.parts.card) = H b)
    (a b : Equiv.Perm (Fin 4)) :
    (∑ π : Equiv.Perm (Fin 4), (2 : ℂ) ^ (π⁻¹ * a).partition.parts.card *
      2 ^ (π⁻¹ * b).partition.parts.card) = H (a⁻¹ * b) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft a)]
  calc
    _ = ∑ τ : Equiv.Perm (Fin 4), (2 : ℂ) ^ τ.partition.parts.card *
        2 ^ (τ⁻¹ * (a⁻¹ * b)).partition.parts.card := by
      apply Finset.sum_congr rfl
      intro τ _
      simp only [Equiv.coe_mulLeft]
      rw [show (a * τ)⁻¹ * a = τ⁻¹ by group,
        show (a * τ)⁻¹ * b = τ⁻¹ * (a⁻¹ * b) by group]
      simp only [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType,
        Equiv.Perm.cycleType_inv]
    _ = _ := hH _

private theorem fourQubit_scalar_contraction :
    let W := fun a b : Equiv.Perm (Fin 4) => K4.wgVal 4 (a⁻¹ * b)
    let K := fun a b : Equiv.Perm (Fin 4) => (2 : ℂ) ^ (a⁻¹ * b).partition.parts.card
    let f := fun σ : Equiv.Perm (Fin 4) =>
      ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (8 : ℤ)
        else if σ.cycleType = {3} then 4 else 16) : ℂ)
    (∑ γ : Fin 2 → Equiv.Perm (Fin 4), ∑ τ : Fin 2 → Equiv.Perm (Fin 4),
      ∑ σ : Fin 2 → Equiv.Perm (Fin 4), ∑ π : Fin 2 → Equiv.Perm (Fin 4),
        (W (σ 0) (π 0) * W (σ 1) (π 1)) *
        (W (γ 0) (τ 0) * W (γ 1) (τ 1)) *
        (K (π 0) (γ 0) * K (π 0) (γ 1) *
          K (π 1) (γ 0) * K (π 1) (γ 1)) *
        ((1 / 16 : ℂ) * f (τ 0) ^ 2 * f (τ 1) ^ 2)) = 27401 / 120050 := by
  classical
  intro W K f
  let h := fun σ : Equiv.Perm (Fin 4) =>
    ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (-4 : ℤ)
      else if σ.cycleType = {3} then 3 else 10) : ℂ) / 7
  let H := fun σ : Equiv.Perm (Fin 4) =>
    ((if σ.cycleType = {4} then (528 : ℤ)
      else if σ.cycleType = {3} then 588
      else if σ.cycleType = {2, 2} then 552
      else if σ.cycleType = {2} then 672 else 840) : ℂ)
  have hH (b : Equiv.Perm (Fin 4)) :
      (∑ a : Equiv.Perm (Fin 4), (2 : ℂ) ^ a.partition.parts.card *
        2 ^ (a⁻¹ * b).partition.parts.card) = H b := by
    dsimp only [H]
    have hb := congrArg (fun z : ℤ => (z : ℂ)) (overlap_all b)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ite,
      Int.cast_ofNat] using hb
  have hW (b : Equiv.Perm (Fin 4)) : ∑ a, W a b = 1 / 840 := wg_column_complex b
  have hf (a : Equiv.Perm (Fin 4)) : ∑ b, W a b * f b ^ 2 = h a := by
    simpa only [W, f, h, Int.cast_ite, Int.cast_ofNat, Int.cast_neg] using
      weighted_cap_complex a
  have hK (a b : Equiv.Perm (Fin 4)) : ∑ x, K x a * K x b = H (a⁻¹ * b) :=
    fourQubit_shifted_overlap H hH a b
  have hc := fourQubit_contract_sum W K f h (fun a b => H (a⁻¹ * b)) (1 / 16) (1 / 840)
    hW hf hK
  rw [hc]
  have hpair : (∑ γ : Fin 2 → Equiv.Perm (Fin 4),
      H ((γ 0)⁻¹ * γ 1) ^ 2 * h (γ 0) * h (γ 1)) =
      ∑ a : Equiv.Perm (Fin 4), ∑ b : Equiv.Perm (Fin 4),
        H (a⁻¹ * b) ^ 2 * h a * h b := by
    calc
      _ = ∑ p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
          H (p.1⁻¹ * p.2) ^ 2 * h p.1 * h p.2 :=
        Fintype.sum_equiv (finTwoArrowEquiv _) _ _ (fun _ => rfl)
      _ = _ := Fintype.sum_prod_type _
  rw [hpair]
  calc
    _ = (∑ a : Equiv.Perm (Fin 4), ∑ b : Equiv.Perm (Fin 4),
        H (a⁻¹ * b) ^ 2 * h a * h b) / (16 * 840 ^ 2) := by ring
    _ = _ := by
      simpa only [H, h, Int.cast_ite, Int.cast_ofNat, Int.cast_neg] using
        fourQubit_scalar_table

/-- The exact expected stabilizer purity of `|0000⟩` after independent Haar
gates on `(0,1),(2,3)`, then `(1,2),(3,0)`. This is an expectation of purity,
not an expectation of its logarithm. Gate order is fixed by the explicit schedule.
The scalar alone cannot detect a relabeling of this symmetric setup. -/
theorem fourQubit_integral_stabilizerPurity_value :
    let ρ₀ : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ := Matrix.single 0 0 1
    let eA : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
    let eB := eA.trans (finRotate 4)
    let sitesA := fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans eA.toEmbedding
    let sitesB := fun g : Fin 2 =>
      (Function.Embedding.sectR g (Fin 2)).trans eB.toEmbedding
    let sites := Fin.append sitesA sitesB
    let U := fun samples : Fin 4 → Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ =>
      (List.ofFn fun i => localGate 2 (sites i) (samples i)).reverse.prod
    (∫ samples, stabilizerPurity ((U samples : Matrix _ _ ℂ) * ρ₀ *
      (U samples : Matrix _ _ ℂ)ᴴ)
      ∂Measure.pi (fun _ : Fin 4 => haarProb (2 ^ 2)) : ℝ) = 27401 / 120050 := by
  classical
  intro ρ₀ eA eB sitesA sitesB sites U
  let A := fun a : Fin 4 → (Fin 1 ⊕ Fin 3) =>
    (Matrix.piProd fun i => PauliMatrix.pauliMatrix (a i)).submatrix
      finFunctionFinEquiv.symm finFunctionFinEquiv.symm
  let Q := (2 ^ 4 : ℂ)⁻¹ • ∑ a, Matrix.piProd fun _ : Fin 4 => A a
  let Φ := fun block : Fin 2 ↪ Fin 4 =>
    momentOp 4 ((haarProb (2 ^ 2)).map (localGate 2 block))
  let restrict := fun (e : Fin 2 × Fin 2 ≃ Fin 4)
    (z : Fin 4 → Fin (2 ^ 4)) (g : Fin 2) =>
      fun c => finFunctionFinEquiv (fun a => finFunctionFinEquiv.symm (z c) (e (g, a)))
  let P := fun (e : Fin 2 × Fin 2 ≃ Fin 4) (σ : Fin 2 → Equiv.Perm (Fin 4)) =>
    (Matrix.piProd fun g => (Matrix.permMatrixHom
      ((σ g).arrowCongr (Equiv.refl (Fin (2 ^ 2)))) :
        Matrix (Fin 4 → Fin (2 ^ 2)) (Fin 4 → Fin (2 ^ 2)) ℂ)).submatrix
          (restrict e) (restrict e)
  let w := fun σ π : Fin 2 → Equiv.Perm (Fin 4) =>
    K4.wgVal 4 ((σ 0)⁻¹ * π 0) * K4.wgVal 4 ((σ 1)⁻¹ * π 1)
  let f := fun σ : Equiv.Perm (Fin 4) =>
    ((if σ.cycleType = {4} ∨ σ.cycleType = {2} then (8 : ℤ)
      else if σ.cycleType = {3} then 4 else 16) : ℂ)
  have hinit (σ : Fin 2 → Equiv.Perm (Fin 4)) :
      ((Matrix.piProd fun _ : Fin 4 => ρ₀) * P eA σ).trace = 1 :=
    fourQubit_initial_cap eA σ
  have hcap (τ : Fin 2 → Equiv.Perm (Fin 4)) :
      ((P eB τ)ᴴ * Q).trace = (1 / 16 : ℂ) * f (τ 0) ^ 2 * f (τ 1) ^ 2 :=
    fourQubit_pauli_cap eB τ
  have hoverlap (π γ : Fin 2 → Equiv.Perm (Fin 4)) :
      ((P eA π)ᴴ * P eB γ).trace =
        (2 : ℂ) ^ ((π 0)⁻¹ * γ 0).partition.parts.card *
          2 ^ ((π 0)⁻¹ * γ 1).partition.parts.card *
          2 ^ ((π 1)⁻¹ * γ 0).partition.parts.card *
          2 ^ ((π 1)⁻¹ * γ 1).partition.parts.card := by
    simpa only [Fin.prod_univ_two, mul_assoc] using fourQubit_layerPerm_overlap π γ
  have hi : ((∫ samples, stabilizerPurity ((U samples : Matrix _ _ ℂ) * ρ₀ *
      (U samples : Matrix _ _ ℂ)ᴴ)
      ∂Measure.pi (fun _ : Fin 4 => haarProb (2 ^ 2)) : ℝ) : ℂ) =
      ((Matrix.piProd fun _ : Fin 4 => ρ₀) *
        (List.ofFn fun g => Φ (sitesA g)).prod
          ((List.ofFn fun g => Φ (sitesB g)).prod Q)).trace :=
    fourQubit_integral_stabilizerPurity
  have hm : (List.ofFn fun g => Φ (sitesA g)).prod
      ((List.ofFn fun g => Φ (sitesB g)).prod Q) =
      ∑ γ : Fin 2 → Equiv.Perm (Fin 4), ∑ τ : Fin 2 → Equiv.Perm (Fin 4),
        ∑ σ : Fin 2 → Equiv.Perm (Fin 4), ∑ π : Fin 2 → Equiv.Perm (Fin 4),
          (w σ π * w γ τ * ((P eA π)ᴴ * P eB γ).trace *
            ((P eB τ)ᴴ * Q).trace) • P eA σ :=
    fourQubit_twoLayer_moment Q
  apply Complex.ofReal_injective
  rw [hi, hm]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    hinit, smul_eq_mul, mul_one, hcap, hoverlap]
  calc
    _ = (27401 : ℂ) / 120050 := fourQubit_scalar_contraction
    _ = _ := by norm_num

end MagicMonotone
