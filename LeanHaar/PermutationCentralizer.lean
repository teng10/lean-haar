/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

import LeanHaar.TensorPower

/-!
# The centralizer of the tensor-factor permutation action

For every dimension `d` and tensor degree `k`, an endomorphism of `V^{⊗k}` that commutes with
all permutations of the tensor factors lies in the linear span of the diagonal operators
`g^{⊗k}`. This is the polynomial, or First Fundamental Theorem, part of Schur-Weyl duality. It
does not use the double-centralizer theorem and has no restriction on `d` and `k`.

## Main results

* `MultilinearMap.polarization`: summing a multilinear map over all permutations of its
  arguments gives a signed sum of its values on constant families.
* `PiTensorProduct.reindex_arrowCongr_map`, `PiTensorProduct.reindex_conj_map`: transporting
  `PiTensorProduct.map f` along a reindexing reindexes the family `f`.
* `PiTensorProduct.span_range_map_eq_top`: the tensor products `PiTensorProduct.map f` of
  linear maps span all linear maps between finite tensor products of finite free modules.
* `SchurWeyl.centralizer_permImage_subset_span_diagImage`: the permutation centralizer
  is contained in the diagonal span.

## Implementation notes

The proof uses no coordinates. An operator `X` commuting with every `W_σ` equals
`(k!)⁻¹ • ∑ σ, W_σ X W_σ⁻¹`. In Lean, conjugation uses the equivalence
`PiTensorProduct.reindex ℂ _ σ`, whose underlying linear map is `permOp d σ`.
The symmetrization `Y ↦ ∑ σ, W_σ Y W_σ⁻¹` is linear, so by
`PiTensorProduct.span_range_map_eq_top` it suffices to evaluate it on the operators `map g`.
There it gives `∑ σ, map (g ∘ σ)`, which `MultilinearMap.polarization` writes as a signed sum
of diagonal operators. The general lemmas only involve Mathlib notions.
-/

open scoped Finset TensorProduct

namespace MultilinearMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommGroup N]
  [Module R N] [Fintype ι] [DecidableEq ι]

/-- **Polarization.** Summing a multilinear map over all permutations of its arguments gives a
signed sum of its values on constant families, one for each subset of the arguments. -/
theorem polarization (f : MultilinearMap R (fun _ : ι ↦ M) N) (v : ι → M) :
    ∑ σ : Equiv.Perm ι, f (fun i ↦ v (σ i)) =
      ∑ s : Finset ι, (-1 : ℤ) ^ #sᶜ • f (fun _ ↦ ∑ i ∈ s, v i) := by
  -- `miss i` is the set of maps `r : ι → ι` whose range misses `i`.
  let miss (i : ι) : Finset (ι → ι) := {r | ∀ j, r j ≠ i}
  have mem_inf_compl_miss (r : ι → ι) :
      r ∈ Finset.univ.inf (fun i ↦ (miss i)ᶜ) ↔ Function.Bijective r := by
    rw [← Finite.surjective_iff_bijective]
    simp [miss, Finset.mem_inf, Function.Surjective]
  calc ∑ σ : Equiv.Perm ι, f (fun i ↦ v (σ i))
      = ∑ r ∈ Finset.univ.inf fun i ↦ (miss i)ᶜ, f (fun i ↦ v (r i)) := by
        rw [Finset.sum_subtype _ mem_inf_compl_miss]
        exact (Equiv.sum_comp Equiv.bijectiveEquiv fun σ ↦ f fun i ↦ v (σ i)).symm
    -- Inclusion–exclusion over the values that `r` misses.
    _ = ∑ t : Finset ι, (-1 : ℤ) ^ #t • ∑ r ∈ t.inf miss, f (fun i ↦ v (r i)) := by
        rw [Finset.inclusion_exclusion_sum_inf_compl, Finset.powerset_univ]
    -- The maps missing every `i ∈ t` are those with values in `tᶜ`; substitute `t = sᶜ`.
    _ = _ := by
        refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun t ↦ ?_
        rw [compl_compl, f.map_sum_finset (fun _ j ↦ v j) (fun _ ↦ tᶜ)]
        congr 2
        ext r
        simp only [miss, Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and,
          Fintype.mem_piFinset, Finset.mem_compl]
        exact ⟨fun h j hj ↦ h _ hj j rfl, fun h i hi j hj ↦ h j (hj ▸ hi)⟩

end MultilinearMap

namespace PiTensorProduct

section Reindex

variable {R ι ι₂ : Type*} [CommSemiring R] {s t : ι → Type*} [∀ i, AddCommMonoid (s i)]
  [∀ i, Module R (s i)] [∀ i, AddCommMonoid (t i)] [∀ i, Module R (t i)]

/-- Transporting a tensor product of linear maps along a reindexing reindexes the family. -/
theorem reindex_arrowCongr_map (e : ι ≃ ι₂) (f : ∀ i, s i →ₗ[R] t i) :
    (reindex R s e).arrowCongr (reindex R t e) (map f) = map fun i ↦ f (e.symm i) :=
  (LinearEquiv.comp_toLinearMap_symm_eq _ _).2 (map_comp_reindex_eq f e).symm

/-- Conjugating a tensor product of endomorphisms by a reindexing reindexes the family. -/
theorem reindex_conj_map (e : ι ≃ ι₂) (f : ∀ i, Module.End R (s i)) :
    (reindex R s e).conj (map f) = map fun i ↦ f (e.symm i) :=
  reindex_arrowCongr_map e f

end Reindex

/-- The tensor products `map f` of linear maps span the linear maps between finite tensor
products, provided the domains are finite free modules. -/
theorem span_range_map_eq_top {R ι : Type*} [CommRing R] [Finite ι] {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Submodule.span R (Set.range fun f : (∀ i, M i →ₗ[R] N i) ↦ map f) = ⊤ := by
  have := Fintype.ofFinite ι
  have : Module.Free R (⨂[R] i, M i) :=
    .of_basis (Basis.piTensorProduct fun i ↦ Module.Free.chooseBasis R (M i))
  set S := Submodule.span R (Set.range fun f : (∀ i, M i →ₗ[R] N i) ↦ map f)
  -- The surjection `(⨂ᵢ Mᵢ*) ⊗ (⨂ᵢ Nᵢ) → (⨂ᵢ Mᵢ)* ⊗ (⨂ᵢ Nᵢ) → Hom (⨂ᵢ Mᵢ) (⨂ᵢ Nᵢ)`.
  let Φ := dualTensorHom R (⨂[R] i, M i) (⨂[R] i, N i) ∘ₗ dualDistrib.rTensor (⨂[R] i, N i)
  have hΦ : Function.Surjective Φ :=
    dualTensorHom_bijective.2.comp (dualDistribEquiv.rTensor (⨂[R] i, N i)).surjective
  -- `Φ` sends pure tensors to tensor products of rank-one maps, which lie in `S`.
  have hS : S.mkQ ∘ₗ Φ = 0 := by
    ext φ v
    change S.mkQ (Φ (tprod R φ ⊗ₜ tprod R v)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.subset_span ⟨fun i ↦ dualTensorHom R _ _ (φ i ⊗ₜ v i), ?_⟩
    ext w
    simp [Φ, MultilinearMap.map_smul_univ]
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 hΦ, ← S.ker_mkQ]
  exact LinearMap.range_le_ker_iff.2 hS

end PiTensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-- The symmetrization `∑ σ, W_σ Y W_σ⁻¹` of any operator `Y` lies in the span of the diagonal
operators. -/
private theorem sum_conj_mem_span_diagImage (Y : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ))) :
    ∑ σ : Equiv.Perm (Fin k), (PiTensorProduct.reindex ℂ (fun _ : Fin k => Fin d → ℂ) σ).conj Y ∈
      Submodule.span ℂ (Set.range (diagAction d k)) := by
  -- The symmetrization is linear in `Y`, so it suffices to check the generators `map g`.
  let T : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)) →ₗ[ℂ] Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)) :=
    ∑ σ : Equiv.Perm (Fin k), (PiTensorProduct.reindex ℂ (fun _ : Fin k => Fin d → ℂ) σ).conj.toLinearMap
  have hT (Y : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ))) : T Y = ∑ σ, (PiTensorProduct.reindex ℂ (fun _ : Fin k => Fin d → ℂ) σ).conj Y :=
    LinearMap.sum_apply ..
  suffices LinearMap.range T ≤ Submodule.span ℂ (Set.range (diagAction d k)) from hT Y ▸ this ⟨Y, rfl⟩
  rw [LinearMap.range_eq_map, ← PiTensorProduct.span_range_map_eq_top, Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  -- Polarization turns `∑ σ, map (g ∘ σ)` into a signed sum of diagonal operators.
  have hsum : T (PiTensorProduct.map g) =
      ∑ s : Finset (Fin k), (-1 : ℤ) ^ #sᶜ • diagAction d k (∑ i ∈ s, g i) := by
    have hpol := MultilinearMap.polarization (N := Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)))
      (PiTensorProduct.mapMultilinear ℂ _ _) g
    rw [hT]
    exact (Finset.sum_congr rfl fun σ _ ↦ PiTensorProduct.reindex_conj_map σ g).trans
      ((Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
        fun σ ↦ PiTensorProduct.map fun i ↦ g (σ i)).trans hpol)
  rw [hsum]
  exact Submodule.sum_mem _ fun s _ ↦ Int.cast_smul_eq_zsmul ℂ ((-1 : ℤ) ^ #sᶜ)
    (diagAction d k (∑ i ∈ s, g i)) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- **First Fundamental Theorem**: the permutation centralizer is contained in the diagonal span.

An operator `X` commuting with every `W_σ` equals `(k!)⁻¹ • ∑ σ, W_σ X W_σ⁻¹`, and this
symmetrization lies in the span of the diagonal operators. -/
theorem centralizer_permImage_subset_span_diagImage :
    (Set.range (permOp (k := k) d)).centralizer ⊆
    (↑(Submodule.span ℂ (Set.range (diagAction d k))) : Set (Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)))) := by
  intro X hX
  -- A commuting `X` is fixed by each conjugation, so its symmetrization is `k! • X`.
  have hconj (σ : Equiv.Perm (Fin k)) : (PiTensorProduct.reindex ℂ (fun _ : Fin k => Fin d → ℂ) σ).conj X = X :=
    (LinearEquiv.comp_toLinearMap_symm_eq _ _).2 (Set.mem_centralizer_iff.1 hX _ ⟨σ, rfl⟩)
  have h := sum_conj_mem_span_diagImage X
  simp only [hconj, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at h
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Finset.univ_nonempty.card_ne_zero)).1 h

end SchurWeyl
