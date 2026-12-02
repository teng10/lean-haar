/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aesop
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Tactic

import LeanHaar.TensorPower

/-!
# Double Commutant Theorem for the Permutation Algebra

The span of the permutation operators in `End(V^{⊗k})` equals its double centralizer.
This uses Maschke's theorem (semisimplicity of group algebra representations) and the
Jacobson density theorem.

The public tensor permutation operators are defined in `TensorPower`. Their representation
defines the group-algebra module used by Mathlib's semisimplicity and density results.
The auxiliary density constructions are implementation details of this file.
-/

noncomputable section

open scoped TensorProduct MonoidAlgebra

namespace SchurWeyl

variable (d k : ℕ)

/-! ### Range of the algebra homomorphism equals the permutation span -/

/-
The image of `ℂ[S_k] →ₐ[ℂ] End(V^{⊗k})` as a submodule equals the permutation span.
-/
private theorem permAlgHom_range_eq :
    ((permOp (k := k) d).asAlgebraHom).range.toSubmodule =
      Submodule.span ℂ (Set.range (permOp (k := k) d)) := by
  refine' le_antisymm _ _ <;> intro x <;> simp_all +decide [ Submodule.mem_span ];
  · rintro x rfl p hp; exact (by
    induction' x using MonoidAlgebra.induction_on with x y hx hy;
    · rw [(permOp (k := k) d).asAlgebraHom_of x]
      exact hp ⟨ x, rfl ⟩
    · simpa using p.add_mem hy ‹_›;
    · aesop);
  · intro hx;
    contrapose! hx;
    refine' ⟨ Submodule.map ( (permOp (k := k) d).asAlgebraHom |> AlgHom.toLinearMap ) ⊤, _, _ ⟩ <;>
      simp_all +decide [ Set.subset_def ];
    intro σ
    exact ⟨MonoidAlgebra.of ℂ _ σ, (permOp (k := k) d).asAlgebraHom_of σ⟩

/-! ### Connecting centralizers -/

/-
A `ℂ[S_k]`-linear endomorphism of `(permOp d).asModule`, restricted to a `ℂ`-linear map,
lies in the centralizer of the permutation span.
-/
private theorem endModule_mem_centralizer
    (f : Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (permOp (k := k) d).asModule) :
    (f.restrictScalars ℂ : Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ))) ∈
    (↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) :
      Set (Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ)))).centralizer := by
  set F : Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ)) := f.restrictScalars ℂ
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨σ, rfl⟩ := hg
    refine LinearMap.ext fun x => ?_
    have h := congr_arg (permOp (k := k) d).asModuleEquiv
      (f.map_smul (MonoidAlgebra.of ℂ _ σ) ((permOp (k := k) d).asModuleEquiv.symm x))
    simp only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
      ← Representation.asModuleEquiv_symm_map_rho] at h
    exact h.symm
  | zero => rw [zero_mul, mul_zero]
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

/-! ### The Double Commutant Theorem -/

/-- Jacobson density for the finite semisimple group-algebra module. -/
private theorem permModule_toModuleEnd_surjective :
    Function.Surjective (Module.toModuleEnd
      (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (permOp (k := k) d).asModule)
      (S := MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (permOp (k := k) d).asModule) := by
  have : Module.Finite
      (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (permOp (k := k) d).asModule)
      (permOp (k := k) d).asModule := Module.Finite.of_restrictScalars_finite ℂ _ _
  exact Module.Finite.toModuleEnd_moduleEnd_surjective
    (R := MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (M := (permOp (k := k) d).asModule)

/-- **Double Commutant Theorem** for the permutation algebra. -/
theorem double_centralizer_permImage {d k : ℕ} :
    ((↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) :
      Set (Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ)))).centralizer).centralizer ⊆
    (↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) :
      Set (Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ)))) := by
  intro T hT
  let F : Module.End (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (permOp (k := k) d).asModule)
      (permOp (k := k) d).asModule := {
    toFun m := T m
    map_add' := T.map_add
    map_smul' f m := by
      show T (f m) = f (T m)
      have hf_cen := endModule_mem_centralizer d k f
      exact (congr_fun (congr_arg DFunLike.coe (hT _ hf_cen)) m).symm }
  obtain ⟨r, hr⟩ := permModule_toModuleEnd_surjective d k F
  suffices h : T = (permOp (k := k) d).asAlgebraHom r by
    rw [h, ← permAlgHom_range_eq d k]
    exact ⟨r, rfl⟩
  refine LinearMap.ext fun m => ?_
  have := congr_fun (congr_arg DFunLike.coe hr) m
  -- Evaluate the equality of module endomorphisms on the underlying tensor space.
  simp only [Module.toModuleEnd_apply] at this
  exact this.symm

end SchurWeyl

end
