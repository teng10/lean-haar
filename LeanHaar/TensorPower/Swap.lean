/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.ForPhyslib.PiProd
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The swap matrix on two tensor factors

`𝔽 d` exchanges the two coordinates of a configuration `Fin 2 → Fin d`.
Its involution, trace, tensor-product contraction and partial-trace identities
are shared by the second moment, QML and classical shadows. They use no Haar integral.
-/

noncomputable section

variable {d : ℕ}

/-- The matrix swapping the two copies of `ℂᵈ`, indexed by their configurations. -/
def 𝔽 (d : ℕ) : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ :=
  Matrix.permMatrixHom ((Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl (Fin d)))

/-- `S₂` consists of the identity and the swap. -/
lemma sum_perm_k2_eq_set_id_swap :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1} := by decide

/-- The swap sends input configuration `J` to output configuration `J ∘ (0 1)`. -/
theorem swap_apply (I J : Fin 2 → Fin d) :
    𝔽 d I J = if I = J ∘ Equiv.swap (0 : Fin 2) 1 then 1 else 0 := by
  have h : ((Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl (Fin d)))⁻¹ I = J ↔
      I = J ∘ Equiv.swap (0 : Fin 2) 1 := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    rfl
  simp only [𝔽, Matrix.permMatrixHom_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, h]

/-- Swapping the two copies twice is the identity matrix. -/
theorem swap_swap : 𝔽 d * 𝔽 d = 1 := by
  unfold 𝔽
  rw [← map_mul]
  have h : (Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl (Fin d)) *
      (Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl (Fin d)) = 1 := by
    ext I i
    simp
  rw [h, map_one]

/-- Only configurations with equal coordinates are fixed by the swap, so `Tr(𝔽) = d`. -/
theorem trace_k2_swap : (𝔽 d).trace = d := by
  simp only [Matrix.trace, Matrix.diag_apply, swap_apply]
  have h_eq (I : Fin 2 → Fin d) :
      (I = I ∘ Equiv.swap (0 : Fin 2) 1) ↔ I 0 = I 1 := by
    constructor
    · intro h
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using congrFun h 0
    · intro h
      funext i
      fin_cases i <;> simp [Function.comp_apply, h]
  simp_rw [h_eq]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin d))
    (fun I : Fin 2 → Fin d => if I 0 = I 1 then (1 : ℂ) else 0)
    (fun p : Fin d × Fin d => if p.1 = p.2 then (1 : ℂ) else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]

namespace SchurWeyl

/-- The swap trick: `Tr(𝔽 (A₀ ⊗ A₁)) = Tr(A₀ A₁)`. -/
theorem trace_swap_mul_piProd (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ) :
    (𝔽 d * Matrix.piProd A).trace = (A 0 * A 1).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hinner (I : Fin 2 → Fin d) :
      (∑ J : Fin 2 → Fin d, 𝔽 d I J * Matrix.piProd A J I) =
        A 0 (I 1) (I 0) * A 1 (I 0) (I 1) := by
    rw [Finset.sum_eq_single (I ∘ Equiv.swap 0 1)]
    · have hI : I = (I ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 := by funext i; simp
      rw [swap_apply, ite_eq_left hI]
      simp [Matrix.piProd, Fin.prod_univ_two]
    · intro J _ hJ
      rw [swap_apply, ite_eq_right, zero_mul]
      intro h
      apply hJ
      funext i
      have hi := congrFun h (Equiv.swap 0 1 i)
      simpa using hi.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun I _ => hinner I]
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin d))
    (fun I : Fin 2 → Fin d => A 0 (I 1) (I 0) * A 1 (I 0) (I 1))
    (fun p : Fin d × Fin d => A 0 p.2 p.1 * A 1 p.1 p.2) (fun _ => rfl),
    Fintype.sum_prod_type, Finset.sum_comm]

/-- Entrywise partial-trace identity
`Tr₁((ρ ⊗ I) (a I + b 𝔽)) = a Tr(ρ) I + b ρ`, for arbitrary complex matrices `ρ`. -/
theorem contract_smul_id_add_smul_swap (a b : ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ∑ p : Fin d × Fin d, ρ p.1 p.2 *
        (a • (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) + b • 𝔽 d)
          ![p.2, i] ![p.1, j] =
      a * ρ.trace * (if i = j then 1 else 0) + b * ρ i j := by
  have h_id : ∑ p : Fin d × Fin d, ρ p.1 p.2 *
      (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) ![p.2, i] ![p.1, j] =
      ρ.trace * (if i = j then 1 else 0) := by
    by_cases h : i = j <;> simp [Matrix.trace, Matrix.one_apply, Fintype.sum_prod_type,
      funext_iff, Fin.forall_fin_two, h, eq_comm]
  have h_swap : ∑ p : Fin d × Fin d, ρ p.1 p.2 *
      𝔽 d ![p.2, i] ![p.1, j] = ρ i j := by
    simp [swap_apply, Fintype.sum_prod_type, funext_iff, Fin.forall_fin_two,
      and_comm, ite_and]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  calc _ = a *
        (∑ p : Fin d × Fin d, ρ p.1 p.2 *
          (1 : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) ![p.2, i] ![p.1, j]) +
        b * ∑ p : Fin d × Fin d, ρ p.1 p.2 * 𝔽 d ![p.2, i] ![p.1, j] := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ = _ := by rw [h_id, h_swap, mul_assoc]

end SchurWeyl
