/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Haar
import LeanHaar.TensorPower.PiProd
import LeanHaar.WeingartenInverse
import QuantumInfo.Channels.Unbundled
import QuantumInfo.Channels.Dual
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Matrix moments of unitary ensembles

For a finite measure `μ` on `U(d)`, `momentChannel k μ` sends a matrix `X` on
`k` copies of `ℂᵈ` to `∫ U, (U†)⊗k X U⊗k ∂μ`. Rows and columns are configurations
`Fin k → Fin d`. This is a complex-linear `MatrixMap`, defined as an integral of matrices;
`momentChannel_apply` gives its entries.
The measure need not be normalized. Taking `μ = haarProb d` gives the Haar moment.

Writing `A_U = U⊗k`, Physlib's output-input Choi convention gives
`J(Mμ)[(I,a),(J,b)] = ∫ U, conj (A_U a I) * A_U b J ∂μ`.
Complete positivity holds for every finite measure. For probability measures,
the moment is unital and trace preserving. For independent gates in chronological order
`U₀, …, Uₙ₋₁`, the total unitary is `Uₙ₋₁ ⋯ U₀` and its Heisenberg moment is
`M₀ ⋯ Mₙ₋₁` (composition of linear maps).

This module temporarily coexists with `momentOp` while consumers migrate.
`momentChannel_eq_momentOp` proves agreement; the Haar span and coefficient theorems
below follow directly from Schur-Weyl and the new channel's trace identities.
The final section relates matrix channels to transfer matrices, Choi matrices, and the
Hilbert–Schmidt adjoint using the same row–column vectorization.
-/

noncomputable section

open MeasureTheory
open scoped Matrix ComplexOrder

namespace SchurWeyl

variable {d D : ℕ}

/-- Each entry of `U ↦ (U†)⊗k X U⊗k` is continuous on the unitary group. -/
private theorem continuous_momentChannel_entry (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (I J : Fin k → Fin d) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) I J := by
  have h : Continuous fun U : Matrix (Fin d) (Fin d) ℂ =>
      ((Matrix.piProd fun _ : Fin k => star U) * X *
        Matrix.piProd fun _ : Fin k => U) I J := by
    simp only [Matrix.mul_apply, Matrix.piProd, Matrix.of_apply, Matrix.star_apply]
    fun_prop
  exact h.comp continuous_subtype_val

/-- Every entry of a conjugated matrix is integrable against a finite unitary ensemble. -/
private theorem integrable_momentChannel_entry (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (I J : Fin k → Fin d) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) I J) μ :=
  (continuous_momentChannel_entry k X I J).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The matrix `(U†)⊗k X U⊗k` depends continuously on `U`. -/
theorem continuous_conj_tensorPower (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ) :=
  continuous_pi fun I => continuous_pi fun J => continuous_momentChannel_entry k X I J

open scoped Matrix.Norms.L2Operator in
/-- The matrix `(U†)⊗k X U⊗k` is integrable against a finite unitary ensemble. -/
private theorem integrable_conj_tensorPower (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) μ :=
  (continuous_conj_tensorPower k X).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

open scoped Matrix.Norms.L2Operator in
/-- The `k`-copy Heisenberg moment of a finite measure `μ` on `U(d)`:
`X ↦ ∫ U, (U†)⊗k X U⊗k ∂μ`. Rows and columns are configurations `Fin k → Fin d`.
The integral is Mathlib's integral of matrices, with the L2 operator norm switched on
for this definition only; `momentChannel_apply` gives it entry by entry. -/
def momentChannel (k : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsFiniteMeasure μ] : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ where
  toFun X := ∫ U,
    let V := Matrix.piProd (fun _ : Fin k => U.val)
    Vᴴ * X * V ∂μ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    simpa only [Matrix.conjTranspose_piProd, Matrix.star_eq_conjTranspose] using
      integral_add (integrable_conj_tensorPower k μ X) (integrable_conj_tensorPower k μ Y)
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    exact integral_smul c _

open scoped Matrix.Norms.L2Operator in
/-- The `(I, J)` entry of the moment is the integral of that entry of `(U†)⊗k X U⊗k`. -/
theorem momentChannel_apply (k : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsFiniteMeasure μ] (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (I J : Fin k → Fin d) :
    momentChannel k μ X I J =
      ∫ U, ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) I J ∂μ := by
  let L : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ I J)
  simp only [momentChannel, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_piProd]
  simp only [← Matrix.star_eq_conjTranspose]
  exact
    (L.integral_comp_comm (integrable_conj_tensorPower k μ X)).symm

/-- Every finite unitary-ensemble channel commutes with conjugate transpose,
including on inputs that are not Hermitian. -/
theorem momentChannel_conjTranspose (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    momentChannel k μ Xᴴ = (momentChannel k μ X)ᴴ := by
  ext I J
  rw [momentChannel_apply, Matrix.conjTranspose_apply, momentChannel_apply]
  calc
    _ = ∫ U, star (((Matrix.piProd fun _ : Fin k => star U.val) * X *
        Matrix.piProd fun _ : Fin k => U.val) J I) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with U
      change _ = (((Matrix.piProd fun _ : Fin k => star U.val) * X *
        Matrix.piProd fun _ : Fin k => U.val)ᴴ) I J
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_piProd, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := integral_conj

/-- A deterministic unitary ensemble gives its Heisenberg conjugation channel. -/
theorem momentChannel_dirac (k : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    momentChannel k (Measure.dirac U) =
      MatrixMap.conj ((Matrix.piProd fun _ : Fin k => U.val)ᴴ) := by
  ext X I J
  rw [momentChannel_apply, integral_dirac, MatrixMap.conj_apply]
  simp only [Matrix.conjTranspose_piProd, Matrix.conjTranspose_conjTranspose,
    Matrix.star_eq_conjTranspose]

/-- Equal ensemble measures give equal moments, independently of their finiteness witnesses. -/
theorem momentChannel_congr (k : ℕ) {μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    momentChannel k μ = momentChannel k ν := by
  subst h
  rfl

open scoped Matrix.Norms.L2Operator in
/-- Every scalar linear functional of `U ↦ (U†)⊗k X U⊗k` is integrable for a finite
unitary ensemble. This includes entries, traces, and quadratic forms with fixed vectors. -/
theorem integrable_linearMap_momentChannel (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (L : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      L ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ))) μ :=
  (LinearMap.toContinuousLinearMap L).integrable_comp (integrable_conj_tensorPower k μ X)

open scoped Matrix.Norms.L2Operator in
/-- Scalar linear functionals pass through the ensemble average:
`L(momentChannel k μ X) = ∫ U, L((U†)⊗k X U⊗k) ∂μ`. -/
theorem linearMap_momentChannel (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (L : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ →ₗ[ℂ] ℂ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    L (momentChannel k μ X) =
      ∫ U, L ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) ∂μ := by
  simp only [momentChannel, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_piProd]
  simp only [← Matrix.star_eq_conjTranspose]
  exact
    ((LinearMap.toContinuousLinearMap L).integral_comp_comm
      (integrable_conj_tensorPower k μ X)).symm

/-- Contracting a moment with `Y` gives the corresponding scalar trace integral:
`Tr(Y Φμ(X)) = ∫ U, Tr(Y (U†)⊗k X U⊗k) ∂μ`. -/
theorem trace_mul_momentChannel (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (Y X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    (Y * momentChannel k μ X).trace =
      ∫ U, (Y * ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ))).trace ∂μ :=
  linearMap_momentChannel k μ
    ((Matrix.traceLinearMap (Fin k → Fin d) ℂ ℂ).comp (LinearMap.mulLeft ℂ Y)) X

/-! ## Positivity and normalization -/
private theorem posSemidef_integral_entries {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) (f : Ω → Matrix ι ι ℂ)
    (hf : ∀ i j, Integrable (fun U => f U i j) μ)
    (hpos : ∀ U, (f U).PosSemidef) :
    (Matrix.of fun i j => ∫ U, f U i j ∂μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change star (∫ U, f U j i ∂μ) = ∫ U, f U i j ∂μ
    calc
      _ = ∫ U, star (f U j i) ∂μ := (integral_conj (f := fun U => f U j i)).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun U =>
        congrFun₂ (hpos U).isHermitian.eq i j)
  · intro x
    have heq : star x ⬝ᵥ ((Matrix.of fun i j => ∫ U, f U i j ∂μ) *ᵥ x) =
        ∫ U, star x ⬝ᵥ (f U *ᵥ x) ∂μ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
      simp_rw [Finset.mul_sum, ← integral_mul_const, ← integral_const_mul]
      rw [integral_finsetSum]
      · congr 1
        funext i
        rw [integral_finsetSum]
        exact fun j _ => ((hf i j).mul_const (x j)).const_mul (star (x i))
      · intro i _
        exact integrable_finsetSum _ fun j _ =>
          ((hf i j).mul_const (x j)).const_mul (star (x i))
    rw [heq]
    exact integral_nonneg fun U => (hpos U).dotProduct_mulVec_nonneg x

/-- Averaging unitary conjugations preserves complete positivity for every finite measure;
normalization of the measure is not needed. -/
theorem momentChannel_isCompletelyPositive (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ] :
    (momentChannel k μ).IsCompletelyPositive := by
  rw [MatrixMap.choi_PSD_iff_CP_map]
  have hconj (U : Matrix.unitaryGroup (Fin d) ℂ)
      (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
      MatrixMap.conj (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) X =
      (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ) := by
    rw [MatrixMap.conj_apply, Matrix.conjTranspose_piProd]
    simp only [← Matrix.star_eq_conjTranspose, star_star]
  have hchoi : (momentChannel k μ).choi_matrix = Matrix.of fun i j =>
      ∫ U, (MatrixMap.conj
        (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ))).choi_matrix i j ∂μ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [MatrixMap.choi_matrix, Matrix.of_apply, hconj, momentChannel_apply]
  rw [hchoi]
  apply posSemidef_integral_entries
  · intro ⟨i, a⟩ ⟨j, b⟩
    simpa only [MatrixMap.choi_matrix, hconj] using
      integrable_momentChannel_entry k μ (Matrix.single a b 1) i j
  · intro U
    exact (MatrixMap.choi_PSD_iff_CP_map _).mp (MatrixMap.congruence_CP _)

/-- A normalized unitary ensemble preserves the identity matrix. -/
theorem momentChannel_one (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] :
    momentChannel k μ 1 = 1 := by
  have h (U : Matrix.unitaryGroup (Fin d) ℂ) :
      (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * 1 *
        (Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    rw [Matrix.mul_one, ← Matrix.piProd_mul]
    simp only [Unitary.star_mul_self_of_mem U.prop, Matrix.piProd_one]
  ext I J
  simp only [momentChannel_apply, h]
  simp

/-- The moment of a normalized unitary ensemble is trace preserving. -/
theorem momentChannel_isTracePreserving (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] :
    (momentChannel k μ).IsTracePreserving := by
  intro X
  change (Matrix.traceLinearMap (Fin k → Fin d) ℂ ℂ) (momentChannel k μ X) = _
  rw [linearMap_momentChannel]
  have h (U : Matrix.unitaryGroup (Fin d) ℂ) :
      ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)).trace = X.trace := by
    rw [Matrix.trace_mul_cycle, ← Matrix.piProd_mul]
    simp only [Unitary.mul_star_self_of_mem U.prop, Matrix.piProd_one, Matrix.one_mul]
  change (∫ U, ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
    Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)).trace ∂μ) = X.trace
  simp only [h]
  simp

/-- Copy permutation matrices are fixed by every normalized unitary ensemble. -/
theorem momentChannel_permMatrix (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (σ : Equiv.Perm (Fin k)) :
    momentChannel k μ (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d)))) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) := by
  have h (U : Matrix.unitaryGroup (Fin d) ℂ) :
      (Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) *
        Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) *
          (Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) =
      Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) := by
    rw [Matrix.mul_assoc, (permMatrix_commute_piProd σ (U : Matrix (Fin d) (Fin d) ℂ)).eq,
      ← Matrix.mul_assoc, ← Matrix.piProd_mul]
    simp only [Unitary.star_mul_self_of_mem U.prop, Matrix.piProd_one, Matrix.one_mul]
  ext I J
  simp only [momentChannel_apply, h]
  simp

/-- The moment of a normalized ensemble preserves every trace against a copy permutation. -/
theorem trace_permMatrix_mul_momentChannel (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (σ : Equiv.Perm (Fin k)) (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) * momentChannel k μ X).trace =
      (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) * X).trace := by
  rw [trace_mul_momentChannel]
  have h (U : Matrix.unitaryGroup (Fin d) ℂ) :
      (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) *
        ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
          Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ))).trace =
      (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) * X).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (permMatrix_commute_piProd σ (star (U : Matrix (Fin d) (Fin d) ℂ))).eq,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.piProd_mul]
    simp only [Unitary.mul_star_self_of_mem U.prop, Matrix.piProd_one, Matrix.one_mul]
  simp only [h]
  simp

/-! ## Composition of ensemble laws -/

/-- A change of sampling variables is the pushforward law of the unitary ensemble. -/
theorem momentChannel_map {α : Type*} [MeasurableSpace α] (k : ℕ) (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → Matrix.unitaryGroup (Fin d) ℂ) (hf : Measurable f)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (I J : Fin k → Fin d) :
    momentChannel k (μ.map f) X I J =
      ∫ a, ((Matrix.piProd fun _ : Fin k => star (f a : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (f a : Matrix (Fin d) (Fin d) ℂ)) I J ∂μ := by
  rw [momentChannel_apply, integral_map hf.aemeasurable
    (continuous_momentChannel_entry k X I J).aestronglyMeasurable]

private theorem mul_momentChannel_mul (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsFiniteMeasure μ]
    (A X B : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (I J : Fin k → Fin d) :
    (A * momentChannel k μ X * B) I J =
      ∫ U, (A * ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * X *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ)) * B) I J ∂μ :=
  linearMap_momentChannel k μ
    (((LinearMap.proj J).comp (LinearMap.proj I)).comp
      ((LinearMap.mulRight ℂ B).comp (LinearMap.mulLeft ℂ A))) X

/-- Heisenberg moments reverse convolution: the law of `U V` has moment `Φν ∘ Φμ`. -/
theorem momentChannel_mconv (k : ℕ) (μ ν : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    momentChannel k (μ ∗ₘ ν) = momentChannel k ν * momentChannel k μ := by
  refine LinearMap.ext fun X => ?_
  have hcomp : ∀ x y : Matrix.unitaryGroup (Fin d) ℂ,
      (Matrix.piProd fun _ : Fin k => star (y : Matrix (Fin d) (Fin d) ℂ)) *
          ((Matrix.piProd fun _ : Fin k => star (x : Matrix (Fin d) (Fin d) ℂ)) * X *
            Matrix.piProd fun _ : Fin k => (x : Matrix (Fin d) (Fin d) ℂ)) *
          (Matrix.piProd fun _ : Fin k => (y : Matrix (Fin d) (Fin d) ℂ)) =
        (Matrix.piProd fun _ : Fin k =>
            star ((x * y : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) * X *
          Matrix.piProd fun _ : Fin k =>
            ((x * y : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) := by
    intro x y
    rw [Matrix.UnitaryGroup.mul_val, star_mul, Matrix.piProd_mul, Matrix.piProd_mul]
    simp only [Matrix.mul_assoc]
  ext I J
  have hint : Integrable
      (fun p : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ =>
        ((Matrix.piProd fun _ : Fin k =>
            star ((p.1 * p.2 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) * X *
          Matrix.piProd fun _ : Fin k =>
            ((p.1 * p.2 : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)) I J)
      (μ.prod ν) :=
    ((continuous_momentChannel_entry k X I J).comp continuous_mul).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Module.End.mul_apply, momentChannel_apply k ν, momentChannel_apply k (μ ∗ₘ ν)]
  simp_rw [mul_momentChannel_mul, hcomp]
  rw [integral_mconv (integrable_momentChannel_entry k (μ ∗ₘ ν) X I J)]
  exact integral_integral_swap hint

section IndependentSamples

variable {G : Type*} [Monoid G] [MeasurableSpace G] [MeasurableMul₂ G]

private theorem measurable_reverse_prod (n : ℕ) :
    Measurable (fun samples : Fin n → G => (List.ofFn samples).reverse.prod) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil]; exact measurable_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]
    exact (ih.comp (Measurable.of_eval fun i => measurable_pi_apply i.succ)).mul
      (measurable_pi_apply 0)

/-- Split the law of the chronological product into the tail law followed by the first gate. -/
private theorem map_pi_reverse_prod_succ {n : ℕ} (μ : Fin (n + 1) → Measure G)
    [∀ i, IsFiniteMeasure (μ i)] :
    (Measure.pi μ).map (fun samples => (List.ofFn samples).reverse.prod) =
      ((Measure.pi (fun i : Fin n => μ i.succ)).map
        (fun samples => (List.ofFn samples).reverse.prod)) ∗ₘ μ 0 := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => G) 0).symm
  have he := (measurePreserving_piFinSuccAbove μ 0).symm
  have heq : Measure.map e ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) =
      Measure.pi μ := by simpa only [Fin.zero_succAbove] using he.map_eq
  rw [← heq, Measure.map_map (measurable_reverse_prod _) e.measurable]
  simp only [Function.comp_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk,
    List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
    Fin.cons_zero, Fin.cons_succ, cast_eq]
  rw [← Measure.prod_swap]
  have hf : Measurable (fun x : G × (Fin n → G) =>
      (List.ofFn fun j => x.2 j).reverse.prod * x.1) :=
    ((measurable_reverse_prod n).comp measurable_snd).mul measurable_fst
  rw [Measure.map_map hf measurable_swap]
  simp only [Function.comp_def]
  rw [Measure.mconv]
  have hp := Measure.map_prod_map (Measure.pi fun i : Fin n => μ i.succ) (μ 0)
    (measurable_reverse_prod n) measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map measurable_mul ((measurable_reverse_prod n).prodMap measurable_id)]
  rfl

end IndependentSamples

private theorem momentChannel_pi_id (k : ℕ) {n : ℕ}
    (μ : Fin n → Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [∀ i, IsFiniteMeasure (μ i)] :
    momentChannel k ((Measure.pi μ).map (fun samples => (List.ofFn samples).reverse.prod)) =
      (List.ofFn (fun i => momentChannel k (μ i))).prod := by
  induction n with
  | zero =>
    have hμ : (Measure.pi μ).map (fun samples => (List.ofFn samples).reverse.prod) =
        Measure.dirac (1 : Matrix.unitaryGroup (Fin d) ℂ) := by
      rw [Measure.pi_of_empty μ, Measure.map_dirac'
        (measurable_reverse_prod 0)]
      simp
    rw [momentChannel_congr k hμ]
    simp only [List.ofFn_zero, List.prod_nil]
    ext X I J
    rw [momentChannel_apply, integral_dirac]
    simp
  | succ n ih =>
    rw [momentChannel_congr k (map_pi_reverse_prod_succ μ),
      momentChannel_mconv, ih]
    simp only [List.ofFn_succ, List.prod_cons]

/-- Independent unitary gates act in chronological order: the law of `Uₙ₋₁⋯U₀`
has moment `Φ₀⋯Φₙ₋₁`. Gate laws may be arbitrary finite measures; every occurrence
has its own sample. The measurable maps can place local gates into a larger register. -/
theorem momentChannel_pi {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
    (k : ℕ) (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (gates : ∀ i, α i → Matrix.unitaryGroup (Fin d) ℂ) (hgates : ∀ i, Measurable (gates i)) :
    momentChannel k ((Measure.pi μ).map
      (fun samples => (List.ofFn fun i => gates i (samples i)).reverse.prod)) =
      (List.ofFn fun i => momentChannel k ((μ i).map (gates i))).prod := by
  have hmap := Measure.pi_map_pi (μ := μ) (f := gates) (fun i => (hgates i).aemeasurable)
  have hprod : ((Measure.pi μ).map
        (fun samples => (List.ofFn fun i => gates i (samples i)).reverse.prod)) =
      (Measure.pi (fun i => (μ i).map (gates i))).map
        (fun samples => (List.ofFn samples).reverse.prod) := by
    have hmeas : Measurable (fun samples : ∀ i, α i => fun i => gates i (samples i)) :=
      Measurable.of_eval fun i => (hgates i).comp (measurable_pi_apply i)
    rw [← hmap, Measure.map_map (measurable_reverse_prod n) hmeas]
    rfl
  rw [momentChannel_congr k hprod]
  exact momentChannel_pi_id k _

/-! ## Haar invariance and duality -/

private theorem mconv_haarProb (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] : μ ∗ₘ haarProb d = haarProb d := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_mconv hf]
  simp_rw [lintegral_mul_left_eq_self]
  simp

private theorem haarProb_mconv (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsProbabilityMeasure μ] : haarProb d ∗ₘ μ = haarProb d := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_mconv hf, lintegral_lintegral_swap]
  · simp_rw [lintegral_mul_right_eq_self]
    simp
  · exact (hf.comp measurable_mul).aemeasurable

/-- On observables, applying any probability-ensemble channel to a Haar-averaged
input leaves that input unchanged. -/
theorem momentChannel_mul_haar (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] :
    momentChannel k μ * momentChannel k (haarProb d) = momentChannel k (haarProb d) := by
  rw [← momentChannel_mconv]
  exact momentChannel_congr k (haarProb_mconv μ)

/-- On observables, Haar averaging absorbs any probability-ensemble channel on its input. -/
theorem momentChannel_haar_mul (k : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ] :
    momentChannel k (haarProb d) * momentChannel k μ = momentChannel k (haarProb d) := by
  rw [← momentChannel_mconv]
  exact momentChannel_congr k (mconv_haarProb μ)

/-- The normalized Haar moment is an idempotent channel. -/
theorem momentChannel_haar_idempotent (k : ℕ) :
    momentChannel k (haarProb d) * momentChannel k (haarProb d) =
      momentChannel k (haarProb d) := momentChannel_mul_haar k (haarProb d)

/-- Haar conjugation invariance: `W^{†⊗k} M_H(X) W^{⊗k} = M_H(X)`. -/
theorem momentChannel_haar_conj (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    (Matrix.piProd fun _ : Fin k => star (W : Matrix (Fin d) (Fin d) ℂ)) *
        momentChannel k (haarProb d) X *
        (Matrix.piProd fun _ : Fin k => (W : Matrix (Fin d) (Fin d) ℂ)) =
      momentChannel k (haarProb d) X := by
  have h := congrArg (fun Φ : MatrixMap (Fin k → Fin d) (Fin k → Fin d) ℂ => Φ X)
    (momentChannel_mul_haar k (Measure.dirac W))
  rw [momentChannel_dirac] at h
  simpa only [Module.End.mul_apply, MatrixMap.conj_apply, Matrix.conjTranspose_piProd,
    Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using h

/-- The Haar moment commutes with every unitary tensor power. -/
theorem momentChannel_haar_comm (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    momentChannel k (haarProb d) X *
        (Matrix.piProd fun _ : Fin k => (W : Matrix (Fin d) (Fin d) ℂ)) =
      (Matrix.piProd fun _ : Fin k => (W : Matrix (Fin d) (Fin d) ℂ)) *
        momentChannel k (haarProb d) X := by
  have hunit : (Matrix.piProd fun _ : Fin k => (W : Matrix (Fin d) (Fin d) ℂ)) *
      (Matrix.piProd fun _ : Fin k => star (W : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
    rw [← Matrix.piProd_mul]
    simp only [Matrix.mem_unitaryGroup_iff.mp W.2, Matrix.piProd_one]
  conv_rhs => rw [← momentChannel_haar_conj k X W]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hunit, Matrix.one_mul]

private theorem toLin_momentChannel_haar_mem_span (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    Matrix.toLin (tensorBasis d k) (tensorBasis d k) (momentChannel k (haarProb d) X) ∈
      Submodule.span ℂ (Set.range (permOp (k := k) d)) := by
  refine schur_weyl.le (mem_centralizer_of_comm_unitary _ fun W => ?_)
  apply (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)).injective
  rw [LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k),
    LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k),
    LinearMap.toMatrix_toLin, toMatrix_diagAction_toLin']
  exact momentChannel_haar_comm k X W

/-- P1: the Haar moment lies in the span of the copy-permutation matrices, for all `d,k`. -/
theorem momentChannel_haar_mem_span (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    momentChannel k (haarProb d) X ∈ Submodule.span ℂ
      (Set.range fun σ : Equiv.Perm (Fin k) =>
        (Matrix.permMatrixHom (σ.arrowCongr (Equiv.refl (Fin d))) :
          Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)) := by
  have h := Submodule.mem_map_of_mem
    (f := (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)).toLinearMap)
    (toLin_momentChannel_haar_mem_span k X)
  rw [Submodule.map_span, ← Set.range_comp] at h
  simpa only [LinearEquiv.coe_toLinearMap, LinearMap.toMatrix_toLin,
    Function.comp_def, toMatrix_permOp] using h

/-- The new matrix channel agrees with the original Haar moment after taking coordinates.
This compatibility theorem is temporary during the consumer migration. -/
theorem momentChannel_eq_momentOp (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    momentChannel k (haarProb d) X =
      LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)
        (momentOp (Matrix.toLin (tensorBasis d k) (tensorBasis d k) X)) := by
  rw [toMatrix_momentOp]
  ext I J
  change _ = ∫ U, LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)
    (actOn (Matrix.toLin (tensorBasis d k) (tensorBasis d k) X) U) I J ∂haarProb d
  rw [momentChannel_apply]
  apply integral_congr_ae
  filter_upwards [] with U
  simp only [actOn, LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k),
    toMatrix_diagAction_toLin', LinearMap.toMatrix_toLin, Matrix.mul_assoc]

/-- The trace dual sends the ensemble law `μ` to the law of inverse gates: `M_μ.dual = M_{μ.map star}`. -/
theorem dual_momentChannel (k : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    [IsFiniteMeasure μ] :
    MatrixMap.dual (momentChannel k μ) = momentChannel k (μ.map star) := by
  apply MatrixMap.dual_unique
  intro A B
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      (A * ((Matrix.piProd fun _ : Fin k => star (U : Matrix (Fin d) (Fin d) ℂ)) * B *
        Matrix.piProd fun _ : Fin k => (U : Matrix (Fin d) (Fin d) ℂ))).trace :=
    (continuous_const.matrix_mul (continuous_pi fun I => continuous_pi fun J =>
      continuous_momentChannel_entry k B I J)).matrix_trace
  rw [Matrix.trace_mul_comm, trace_mul_momentChannel, trace_mul_momentChannel,
    integral_map continuous_star.measurable.aemeasurable hc.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [Unitary.coe_star, star_star]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Inversion invariance makes the Haar channel self-dual for the trace pairing. -/
theorem dual_momentChannel_haar (k : ℕ) :
    MatrixMap.dual (momentChannel k (haarProb d)) = momentChannel k (haarProb d) := by
  rw [dual_momentChannel]
  apply momentChannel_congr
  rw [Unitary.star_eq_inv']
  exact Measure.map_inv_eq_self (haarProb d)

/-! ### Haar averages along continuous unitary homomorphisms

For `J : U(d) → U(D)`, `(haarProb d).map J` averages over the image of `J`.
These laws need neither injectivity nor surjectivity of `J`.
-/

/-- A Haar average along a continuous placement absorbs each placed gate on the left. -/
theorem conj_mul_momentChannel_map_haar (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    MatrixMap.conj ((Matrix.piProd fun _ : Fin k => (J U).val)ᴴ) *
      momentChannel k ((haarProb d).map J) = momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_dirac, ← momentChannel_mconv]
  apply momentChannel_congr
  rw [← Measure.map_dirac' (f := J) J.continuous.measurable U]
  calc
    _ = (haarProb d ∗ₘ Measure.dirac U).map J :=
      (Measure.map_mconv_monoidHom J.toMonoidHom J.continuous.measurable).symm
    _ = _ := congrArg (fun μ => μ.map J) (haarProb_mconv _)

/-- A Haar average along a continuous placement absorbs each placed gate on the right. -/
theorem momentChannel_map_haar_mul_conj (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    momentChannel k ((haarProb d).map J) *
      MatrixMap.conj ((Matrix.piProd fun _ : Fin k => (J U).val)ᴴ) =
        momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_dirac, ← momentChannel_mconv]
  apply momentChannel_congr
  rw [← Measure.map_dirac' (f := J) J.continuous.measurable U]
  calc
    _ = (Measure.dirac U ∗ₘ haarProb d).map J :=
      (Measure.map_mconv_monoidHom J.toMonoidHom J.continuous.measurable).symm
    _ = _ := congrArg (fun μ => μ.map J) (mconv_haarProb _)

/-- Averaging independent Haar gates from the same placement twice equals averaging once. -/
theorem momentChannel_map_haar_idempotent (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    momentChannel k ((haarProb d).map J) * momentChannel k ((haarProb d).map J) =
      momentChannel k ((haarProb d).map J) := by
  rw [← momentChannel_mconv]
  apply momentChannel_congr
  calc
    _ = (haarProb d ∗ₘ haarProb d).map J :=
      (Measure.map_mconv_monoidHom J.toMonoidHom J.continuous.measurable).symm
    _ = _ := congrArg (fun μ => μ.map J) (mconv_haarProb _)

/-- Inversion invariance makes every placed Haar channel self-dual for the trace pairing. -/
theorem dual_momentChannel_map_haar (k : ℕ)
    (J : Matrix.unitaryGroup (Fin d) ℂ →ₜ* Matrix.unitaryGroup (Fin D) ℂ) :
    MatrixMap.dual (momentChannel k ((haarProb d).map J)) =
      momentChannel k ((haarProb d).map J) := by
  rw [dual_momentChannel]
  apply momentChannel_congr
  have hJ : Measurable J := J.continuous.measurable
  rw [Measure.map_map continuous_star.measurable hJ]
  have h : star ∘ J = J ∘ Inv.inv := by
    funext U
    simp [Unitary.star_eq_inv, map_inv]
  rw [h, ← Measure.map_map hJ measurable_inv,
    Measure.map_inv_eq_self]

/-! ### Weingarten coefficients on matrices -/

/-- For every `d,k`, the Haar moment has permutation coefficients satisfying
`Tr(P_{σ⁻¹} X) = ∑π cπ G[σ,π]`. No stable-range hypothesis is needed for existence. -/
theorem weingarten_momentChannel_haar (k : ℕ)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      momentChannel k (haarProb d) X =
        ∑ π, c π • Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d))) ∧
      ∀ σ, ((Matrix.permMatrixHom ((σ⁻¹).arrowCongr (Equiv.refl (Fin d))) :
          Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) * X).trace =
        ∑ π, c π * weingartenGram d k σ π := by
  have htr (σ : Equiv.Perm (Fin k))
      (Y : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
      LinearMap.trace ℂ (TensV d k)
          (permOp d σ⁻¹ ∘ₗ Matrix.toLin (tensorBasis d k) (tensorBasis d k) Y) =
        ((Matrix.permMatrixHom ((σ⁻¹).arrowCongr (Equiv.refl (Fin d))) :
          Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) * Y).trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis d k),
      LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k),
      LinearMap.toMatrix_toLin, toMatrix_permOp]
  obtain ⟨c, hM, hc⟩ := weingarten_moment_decomposition_of_props
    (Matrix.toLin (tensorBasis d k) (tensorBasis d k) X)
    (Matrix.toLin (tensorBasis d k) (tensorBasis d k) (momentChannel k (haarProb d) X))
    (toLin_momentChannel_haar_mem_span k X)
    (fun σ => by rw [htr, htr, trace_permMatrix_mul_momentChannel])
  refine ⟨c, ?_, fun σ => ?_⟩
  · have h := congrArg (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)) hM
    simpa only [LinearMap.toMatrix_toLin, map_sum, map_smul, toMatrix_permOp] using h
  · rw [← htr]
    exact hc σ

/-- In the stable range `k ≤ d`, `M_H(X) = ∑π (G⁻¹ b)π Pπ`, where
`G = weingartenGram d k` and `bσ = Tr(P_{σ⁻¹} X)`. -/
theorem momentChannel_haar_eq_sum {k : ℕ} (hk : k ≤ d)
    (X : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    momentChannel k (haarProb d) X =
      ∑ π, ((weingartenGram d k)⁻¹ *ᵥ fun σ =>
        ((Matrix.permMatrixHom ((σ⁻¹).arrowCongr (Equiv.refl (Fin d))) :
          Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) * X).trace) π •
        Matrix.permMatrixHom (π.arrowCongr (Equiv.refl (Fin d))) := by
  obtain ⟨c, hc, hsystem⟩ := weingarten_momentChannel_haar k X
  rw [(weingarten_solution_iff hk).mp hsystem] at hc
  exact hc

section MatrixViews
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transfer matrix acts on row–column vectorization: `vec(Φ X) = T(Φ) vec(X)`. -/
theorem transfer_endVec (Φ : MatrixMap ι ι ℂ) (X : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι) (MatrixMap.toMatrix Φ) (endVec X) = endVec (Φ X) := by
  ext p
  change (LinearMap.toMatrix (Matrix.stdBasis ℂ ι ι) (Matrix.stdBasis ℂ ι ι) Φ *ᵥ
      ((Matrix.stdBasis ℂ ι ι).equivFun X)) p = (Matrix.stdBasis ℂ ι ι).equivFun (Φ X) p
  exact congrFun (LinearMap.toMatrix_mulVec_repr _ _ Φ X) p

/-- With Physlib's output–input Choi indices, `J(X ↦ K X K†) = |vec K⟩⟨vec K|`. -/
theorem choi_conj_endVec (K : Matrix ι ι ℂ) (p r : ι × ι) :
    (MatrixMap.conj K).choi_matrix p r = endVec K p * star (endVec K r) := by
  rcases p with ⟨i,a⟩
  rcases r with ⟨j,b⟩
  simp [MatrixMap.choi_matrix, MatrixMap.conj_apply, Matrix.mul_apply,
    Matrix.single_apply, Matrix.conjTranspose_apply, endVec_apply, ite_and]


/-- The Hilbert–Schmidt adjoint is `B ↦ (Φ.dual B†)†`. The trace dual uses
the bilinear pairing `Tr(A B)`, whereas the inner product is `Tr(A† B)`. -/
theorem adjoint_transfer_endVec (Φ : MatrixMap ι ι ℂ) (B : Matrix ι ι ℂ) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι) (MatrixMap.toMatrix Φ)).adjoint (endVec B) =
      endVec ((Φ.dual Bᴴ)ᴴ) := by
  apply ext_inner_right ℂ
  intro x
  obtain ⟨X, rfl⟩ := endVec.surjective x
  rw [ContinuousLinearMap.adjoint_inner_left, transfer_endVec,
    inner_endVec_endVec, inner_endVec_endVec, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm, MatrixMap.Dual.trace_eq, Matrix.trace_mul_comm]

end MatrixViews

end SchurWeyl
