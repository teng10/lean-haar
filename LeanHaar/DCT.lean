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

The public tensor permutation operators are defined in `TensorPower`. This proof
privately packages their action as a representation and a group-algebra module
to apply Mathlib's semisimplicity and density results. These adapters and the
auxiliary density constructions are implementation details of this file.
-/

noncomputable section

open scoped TensorProduct MonoidAlgebra

namespace SchurWeyl

variable (d k : ℕ)

/-! ### Private group-algebra adapters -/

/-- The permutation representation of `S_k` on the tensor power, obtained by
forgetting the inverses in `permAction`. -/
private def permRep : Representation ℂ (Equiv.Perm (Fin k)) (TensV d k) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (permAction d k)

/-- Abbreviation for the `ℂ[S_k]`-module structure on `V^{⊗k}`. -/
private abbrev PermModule := (permRep d k).asModule

/-! ### Range of the algebra homomorphism equals the permutation span -/

/-
The image of `ℂ[S_k] →ₐ[ℂ] End(V^{⊗k})` as a submodule equals the permutation span.
-/
private theorem permAlgHom_range_eq :
    ((permRep d k).asAlgebraHom).range.toSubmodule =
      Submodule.span ℂ (Set.range (permOp (k := k) d)) := by
  refine' le_antisymm _ _ <;> intro x <;> simp_all +decide [ Submodule.mem_span ];
  · rintro x rfl p hp; exact (by
    induction' x using MonoidAlgebra.induction_on with x y hx hy;
    · rw [(permRep d k).asAlgebraHom_of x]
      exact hp ⟨ x, rfl ⟩
    · simpa using p.add_mem hy ‹_›;
    · aesop);
  · intro hx;
    contrapose! hx;
    refine' ⟨ Submodule.map ( (permRep d k).asAlgebraHom |> AlgHom.toLinearMap ) ⊤, _, _ ⟩ <;> simp_all +decide [ Set.subset_def ];
    intro σ
    exact ⟨MonoidAlgebra.of ℂ _ σ, (permRep d k).asAlgebraHom_of σ⟩

/-! ### Local hypotheses for Maschke and density -/

/-- The natural number cardinality of `S_k` is nonzero in `ℂ` (needed for Maschke). -/
local instance neZero_card_perm : NeZero (Nat.card (Equiv.Perm (Fin k)) : ℂ) := by
  constructor
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne'

/-! ### Module.Finite condition for the density theorem -/

local instance permModule_finite_over_endRing :
    Module.Finite (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (PermModule d k))
      (PermModule d k) :=
  Module.Finite.of_restrictScalars_finite ℂ _ _

/-! ### Connecting centralizers -/

/-
A `ℂ[S_k]`-linear endomorphism of `PermModule`, restricted to a `ℂ`-linear map,
lies in the centralizer of the permutation span.
-/
private theorem endModule_mem_centralizer
    (f : Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (PermModule d k)) :
    (f.restrictScalars ℂ : Module.End ℂ (TensV d k)) ∈
    (↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) : Set (Module.End ℂ (TensV d k))).centralizer := by
  set F : Module.End ℂ (TensV d k) := f.restrictScalars ℂ
  intro g hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨σ, rfl⟩ := hg
    refine LinearMap.ext fun x => ?_
    have h := congr_arg (permRep d k).asModuleEquiv
      (f.map_smul (MonoidAlgebra.of ℂ _ σ) ((permRep d k).asModuleEquiv.symm x))
    simp only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
      ← Representation.asModuleEquiv_symm_map_rho] at h
    exact h.symm
  | zero => rw [zero_mul, mul_zero]
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul c a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

/-- An endomorphism in the double centralizer gives an `End_{ℂ[S_k]}(M)`-linear map. -/
private def doubleCentralizerToEndEndModule
    (T : Module.End ℂ (TensV d k))
    (hT : T ∈ ((↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) : Set _).centralizer).centralizer) :
    Module.End (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (PermModule d k))
      (PermModule d k) where
  toFun m := T m
  map_add' := T.map_add
  map_smul' f m := by
    show T (f m) = f (T m)
    have hf_cen := endModule_mem_centralizer d k f
    exact (congr_fun (congr_arg DFunLike.coe (hT _ hf_cen)) m).symm

/-! ### The Double Commutant Theorem -/

/-- `PermModule` is a semisimple `ℂ[S_k]`-module (Maschke's theorem).

We pin down the `AddCommGroup`/`Module` instances explicitly: in current Mathlib
the generic `Representation.asModule` carries an `AddCommMonoid` derived directly
from the base module together with an `AddCommGroup` that is only *defeq* to it,
and typeclass search does not always reconcile the two when the `AddCommGroup`
variant is forced first (as happens inside `IsSemisimpleModule`). Supplying the
instances by hand avoids that resolution gap. -/
private theorem permModule_isSemisimple :
    @IsSemisimpleModule (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) _ (PermModule d k)
      (Representation.instAddCommGroupAsModule (permRep d k))
      (Representation.instModuleMonoidAlgebraAsModule (permRep d k)) :=
  inferInstance

/-- Surjectivity of `Module.toModuleEnd : ℂ[S_k] → End_{End}(PermModule)`.
This is the Jacobson density input to the double commutant theorem. The instance
arguments are supplied explicitly for the same reason as in
`permModule_isSemisimple`. -/
private theorem permModule_toModuleEnd_surjective :
    Function.Surjective (Module.toModuleEnd
      (Module.End (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (PermModule d k))
      (S := MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (PermModule d k)) :=
  @Module.Finite.toModuleEnd_moduleEnd_surjective
    (MonoidAlgebra ℂ (Equiv.Perm (Fin k))) _ (PermModule d k)
    (Representation.instAddCommGroupAsModule (permRep d k))
    (Representation.instModuleMonoidAlgebraAsModule (permRep d k))
    (permModule_isSemisimple d k)
    (permModule_finite_over_endRing d k)

/-- **Double Commutant Theorem** for the permutation algebra. -/
theorem double_centralizer_permImage {d k : ℕ} :
    ((↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) :
      Set (Module.End ℂ (TensV d k))).centralizer).centralizer ⊆
    (↑(Submodule.span ℂ (Set.range (permOp (k := k) d))) : Set (Module.End ℂ (TensV d k))) := by
  intro T hT
  obtain ⟨r, hr⟩ := permModule_toModuleEnd_surjective d k
    (doubleCentralizerToEndEndModule d k T hT)
  suffices h : T = (permRep d k).asAlgebraHom r by
    rw [h, ← permAlgHom_range_eq d k]
    exact ⟨r, rfl⟩
  refine LinearMap.ext fun m => ?_
  have := congr_fun (congr_arg DFunLike.coe hr) m
  -- Evaluate the equality of module endomorphisms on the underlying tensor space.
  simp only [Module.toModuleEnd_apply] at this
  exact this.symm

end SchurWeyl

end
