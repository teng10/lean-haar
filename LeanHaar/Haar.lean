/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aesop
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Uniformizable

import LeanHaar.TensorPower
import LeanHaar.Commutation
import LeanHaar.TensorPower.Matrix
import LeanHaar.SchurWeyl
import LeanHaar.Weingarten

/-!
# The Haar layer for Weingarten calculus

This file builds the measure-theoretic foundation behind the Weingarten moment operator
and constructs the genuine Haar moment operator
`𝔼_{U∼μ_H}[U^{†⊗k} O U^{⊗k}]` as a (componentwise) integral over the unitary group.

## Main contents

* **Compactness** of the unitary group `U(d) = Matrix.unitaryGroup (Fin d) ℂ`
  (`SchurWeyl.isCompact_unitaryGroup`, `SchurWeyl.instCompactSpaceUnitaryGroup`).
* The **Haar probability measure** `SchurWeyl.haarProb d` on `U(d)`: the normalized
  (left-invariant, regular) Haar measure, with `IsProbabilityMeasure` and
  `IsMulLeftInvariant` instances.
* `SchurWeyl.actOn` — the conjugation action `O ↦ U^{†⊗k} O U^{⊗k}`.
* `SchurWeyl.actOn_piTensorProduct_map` — conjugating a tensor product conjugates each
  factor.
* `SchurWeyl.momentOp` — the Haar moment operator, defined componentwise as the
  Haar average of `actOn O U`.
* `SchurWeyl.momentOp_trace` — property **(P2)**: the moment operator has the same
  `Tr(V_d^†(σ) · )` values as `O` (the constant-integrand identity).
* `SchurWeyl.momentOp_conj_unitary` / `SchurWeyl.momentOp_comm_unitary` — the unitary
  invariance of the moment operator.
* `SchurWeyl.haar_integral_trace_comp_actOn` — scalar trace integrals as contractions
  of `momentOp`, for any tensor order.
-/

noncomputable section

open scoped TensorProduct Matrix
open Matrix MeasureTheory Topology

namespace SchurWeyl

/-! ### Compactness of the unitary group -/

/-- Each entry of a unitary matrix has norm at most `1`. -/
theorem unitary_entry_norm_le_one (d : ℕ) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) : ‖M i j‖ ≤ 1 := by
  have h_unitary : star (M) * M = 1 := by
    exact hM.1
  replace h_unitary := congr_fun ( congr_fun h_unitary j ) j
  simp_all +decide [ Matrix.mul_apply, Complex.ext_iff ]
  exact Real.sqrt_le_iff.mpr ⟨ by positivity, by simpa [ Complex.normSq_apply, sq ] using h_unitary.1 ▸ Finset.single_le_sum ( fun x _ => add_nonneg ( mul_self_nonneg ( M x j |> Complex.re ) ) ( mul_self_nonneg ( M x j |> Complex.im ) ) ) ( Finset.mem_univ i ) ⟩

/-- The unitary group is a closed subset of the space of matrices contained in the
compact "polydisc" of matrices with entries of norm `≤ 1`; hence it is compact. -/
theorem isCompact_unitaryGroup (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have h_unitary_closed : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isClosed_unitary
  refine IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ =>
      Set.pi Set.univ fun _ => Metric.closedBall ( 0 : ℂ ) 1) ?_ h_unitary_closed ?_
  · exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ProperSpace.isCompact_closedBall _ _
  · exact fun M hM => fun i _ j _ => mem_closedBall_zero_iff.mpr ( unitary_entry_norm_le_one d hM i j )

/-- The unitary group is a compact topological space. -/
instance instCompactSpaceUnitaryGroup (d : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup d)

/-! ### Measurable structure and the Haar probability measure -/

/-- The space of matrices is second countable (a finite product of copies of `ℂ`). -/
instance instSecondCountableMatrix (d : ℕ) :
    SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))

/-- The unitary group inherits second countability from its matrix coordinates. -/
instance instSecondCountableUnitaryGroup (d : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology
    (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ))

/-- The Borel σ-algebra on the unitary group. -/
instance instMeasurableSpaceUnitaryGroup (d : ℕ) :
    MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _

instance instBorelSpaceUnitaryGroup (d : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩

/-- The Haar probability measure on `U(d)`, obtained from Mathlib's Haar measure
normalized on the whole compact group. -/
def haarProb (d : ℕ) : Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ))

/-- `haarProb d` is a probability measure. -/
instance instIsProbabilityMeasureHaarProb (d : ℕ) : IsProbabilityMeasure (haarProb d) := by
  constructor
  simpa [haarProb] using
    (Measure.haarMeasure_self
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ))))

/-- The Haar probability measure on `U(d)` inherits Mathlib's Haar-measure instance. -/
instance instIsHaarMeasureHaarProb (d : ℕ) : (haarProb d).IsHaarMeasure := by
  unfold haarProb
  infer_instance

/-- Right translation preserves Haar probability by uniqueness of normalized Haar measure. -/
instance instIsMulRightInvariantHaarProb (d : ℕ) : (haarProb d).IsMulRightInvariant :=
  ⟨fun _ => Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- Inversion preserves Haar probability: the inverse measure is again normalized Haar. -/
instance instIsInvInvariantHaarProb (d : ℕ) : (haarProb d).IsInvInvariant := by
  have : (haarProb d).inv.IsHaarMeasure := {}
  have : IsProbabilityMeasure (haarProb d).inv := ⟨by rw [Measure.inv_apply]; simp⟩
  exact ⟨Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A continuous function on the compact group `U(d)` is Haar integrable. -/
theorem integrable_haarProb_of_continuous {d : ℕ}
    {f : Matrix.unitaryGroup (Fin d) ℂ → ℂ} (hf : Continuous f) :
    Integrable f (haarProb d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ### The conjugation action and the moment operator -/

variable {d k : ℕ}

/-- The conjugation action `O ↦ U^{†⊗k} O U^{⊗k}` on operators, where `U†` is the
conjugate transpose `star U`. -/
def actOn (O : Module.End ℂ (TensV d k)) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Module.End ℂ (TensV d k) :=
  diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ O ∘ₗ
    diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ))

/-- For `fₘ : End(ℂᵈ)`, conjugating `⊗ₘ fₘ : End(TensV d k)` by
`U^{†⊗k} (·) U^{⊗k}` conjugates each factor by `U† (·) U`. -/
theorem actOn_piTensorProduct_map (f : Fin k → Module.End ℂ (Fin d → ℂ))
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    actOn (PiTensorProduct.map f) U =
      PiTensorProduct.map (fun m =>
        Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ f m ∘ₗ
          Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)) := by
  simp only [actOn, diagAction_apply, ← PiTensorProduct.map_comp]

/-- For a unitary `U`, `(U†)^{⊗k} ∘ U^{⊗k} = id`. -/
theorem diagAction_unitary_left (U : Matrix.unitaryGroup (Fin d) ℂ) :
    diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ
      diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)) = LinearMap.id := by
  rw [diagAction_comp, ← Matrix.toLin'_mul, Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.toLin'_one]
  exact map_one (diagAction d k)

/-- For a unitary `U`, `U^{⊗k} ∘ (U†)^{⊗k} = id`. -/
theorem diagAction_unitary_right (U : Matrix.unitaryGroup (Fin d) ℂ) :
    diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ
      diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) = LinearMap.id := by
  rw [diagAction_comp, ← Matrix.toLin'_mul, Matrix.mem_unitaryGroup_iff.mp U.property, Matrix.toLin'_one]
  exact map_one (diagAction d k)

/-
The matrix entry of the conjugation action is a continuous function of `U`.
-/
theorem continuous_actOn_entry (O : Module.End ℂ (TensV d k))
    (I J : Fin k → Fin d) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn O U) I J) := by
  have h : Continuous (fun U : Matrix (Fin d) (Fin d) ℂ =>
      (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (star U))) *
        (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) O * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' U)))) I J) := by
    simp only [Matrix.mul_apply, toMatrix_diagAction,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', Matrix.star_apply]
    fun_prop
  simpa only [actOn, (LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)), Function.comp_def] using
    h.comp (continuous_subtype_val : Continuous
      (fun U : Matrix.unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ)))

/-- Each matrix entry of the conjugation action is `haarProb`-integrable. -/
theorem integrable_actOn_entry (O : Module.End ℂ (TensV d k))
    (I J : Fin k → Fin d) :
    Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn O U) I J) (haarProb d) :=
  (continuous_actOn_entry O I J).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The matrix of the Haar moment operator: the entrywise Haar average of `actOn O U`. -/
def momentMatrix (O : Module.End ℂ (TensV d k)) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  fun I J => ∫ U, LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn O U) I J ∂(haarProb d)

/-- The **Haar moment operator** `𝔼_{U∼μ_H}[U^{†⊗k} O U^{⊗k}]`.
Its matrix in the computational basis is the entrywise Haar average of `actOn O U`. -/
def momentOp (O : Module.End ℂ (TensV d k)) : Module.End ℂ (TensV d k) :=
  Matrix.toLin (tensorBasis d k) (tensorBasis d k) (momentMatrix O)

/-- The matrix of `momentOp O` is `momentMatrix O`. -/
theorem toMatrix_momentOp (O : Module.End ℂ (TensV d k)) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (momentOp O) = momentMatrix O := by
  simp [momentOp]

/-! ### Trace integrals and the moment operator -/

/-- The trace of a composition on `(ℂ^d)^{⊗k}`, expanded in the tensor basis. -/
theorem trace_comp_eq_sum_toMatrix (Y X : Module.End ℂ (TensV d k)) :
    LinearMap.trace ℂ (TensV d k) (Y ∘ₗ X)
      = ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
          LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) Y I J * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X J I := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (tensorBasis d k)]
  have hcomp : LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (Y ∘ₗ X)
      = LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) Y * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X := LinearMap.toMatrix_comp _ _ _ _ _
  rw [hcomp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Each function `U ↦ Tr[Y · actOn P U]` is Haar integrable. -/
theorem integrable_trace_comp_actOn (Y P : Module.End ℂ (TensV d k)) :
    Integrable (fun U => LinearMap.trace ℂ (TensV d k) (Y ∘ₗ actOn P U)) (haarProb d) := by
  simp_rw [trace_comp_eq_sum_toMatrix]
  exact integrable_finsetSum _ fun I _ =>
    integrable_finsetSum _ fun J _ => (integrable_actOn_entry P J I).const_mul _

/-- **Bridge to the moment operator**: averaging a trace against the conjugation action is the
same as contracting with the Haar moment operator. -/
theorem haar_integral_trace_comp_actOn (Y P : Module.End ℂ (TensV d k)) :
    (∫ U, LinearMap.trace ℂ (TensV d k) (Y ∘ₗ actOn P U) ∂(haarProb d))
      = LinearMap.trace ℂ (TensV d k) (Y ∘ₗ momentOp P) := by
  simp_rw [trace_comp_eq_sum_toMatrix]
  refine (integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ =>
    (integrable_actOn_entry P J I).const_mul _).trans (Finset.sum_congr rfl fun I _ => ?_)
  refine (integral_finsetSum _ fun J _ => (integrable_actOn_entry P J I).const_mul _).trans
    (Finset.sum_congr rfl fun J _ => ?_)
  refine (integral_const_mul _ _).trans ?_
  rw [toMatrix_momentOp]
  rfl

/-! ### Property (P2): the trace identity -/

/-
**Pointwise (P2).** Since `V_d^†(σ)` commutes with `U^{⊗k}` and
`U^{⊗k} ∘ (U†)^{⊗k} = id`, conjugating `O` by `U` does not change the value
`Tr(V_d^†(σ) · )`.
-/
theorem trace_permOp_inv_actOn (σ : Equiv.Perm (Fin k)) (O : Module.End ℂ (TensV d k))
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ actOn O U) =
      LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ O) := by
  have hPD : permOp d σ⁻¹ ∘ₗ diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) =
      diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ permOp d σ⁻¹ :=
    SchurWeyl.permAction_diagAction_comm σ⁻¹ _
  calc LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ actOn O U)
      = LinearMap.trace ℂ (TensV d k)
          (diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ
            (permOp d σ⁻¹ ∘ₗ O ∘ₗ
              diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)))) := by
        rw [actOn, ← LinearMap.comp_assoc, hPD, LinearMap.comp_assoc]
    _ = LinearMap.trace ℂ (TensV d k)
          ((permOp d σ⁻¹ ∘ₗ O ∘ₗ
              diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ
            diagAction d k (Matrix.toLin' (star (U : Matrix (Fin d) (Fin d) ℂ)))) :=
        LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ O) := by
        rw [LinearMap.comp_assoc, LinearMap.comp_assoc, diagAction_unitary_right, LinearMap.comp_id]

/-
**Property (P2).** The Haar moment operator has the same `Tr(V_d^†(σ) · )` values
as `O` for every permutation `σ`.
-/
theorem momentOp_trace (σ : Equiv.Perm (Fin k)) (O : Module.End ℂ (TensV d k)) :
    LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ momentOp O) =
      LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ O) := by
  rw [← haar_integral_trace_comp_actOn]
  simp_rw [trace_permOp_inv_actOn]
  simp

/-! ### Unitary invariance of the moment operator -/

/-- Heisenberg conjugation reverses composition: acting first by `U`, then by `W`,
is conjugation by `U * W`. -/
theorem conj_actOn (O : Module.End ℂ (TensV d k)) (W U : Matrix.unitaryGroup (Fin d) ℂ) :
    actOn (actOn O U) W = actOn O (U * W) := by
  simp [actOn, Matrix.toLin'_mul, ← diagAction_comp, LinearMap.comp_assoc]

/-- **Unitary invariance (P1).** The Haar moment is fixed by Heisenberg conjugation.
This follows by right translation of the Haar variable. -/
theorem momentOp_conj_unitary (O : Module.End ℂ (TensV d k))
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    actOn (momentOp O) W = momentOp O := by
  apply (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)).injective
  ext I J
  have h_integral :
      (∫ U, LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn O (U * W)) I J ∂haarProb d) =
        LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (momentOp O) I J := by
    simpa only [toMatrix_momentOp, momentMatrix] using
      (integral_mul_right_eq_self (μ := haarProb d)
        (fun U => LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn O U) I J) W)
  rw [← h_integral]
  simp_rw [← conj_actOn O W]
  have h_conj (X : Module.End ℂ (TensV d k)) :
      LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (actOn X W) =
        LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (star (W : Matrix (Fin d) (Fin d) ℂ)))) *
          LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X *
          LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ))) := by
    rw [actOn, (LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)), (LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)), Matrix.mul_assoc]
  simp_rw [h_conj, Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((integrable_actOn_entry O j i).const_mul _).mul_const _]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ fun j _ =>
    ((integrable_actOn_entry O j i).const_mul _).mul_const _]
  simp only [integral_mul_const, integral_const_mul, toMatrix_momentOp, momentMatrix]


/-- The Haar moment operator commutes with `W^{⊗k}` for every unitary `W`. -/
theorem momentOp_comm_unitary (O : Module.End ℂ (TensV d k))
    (W : Matrix.unitaryGroup (Fin d) ℂ) :
    momentOp O ∘ₗ diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) =
      diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ momentOp O := by
  have h := congrArg
    (fun X => diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X)
    (momentOp_conj_unitary O W)
  simpa only [actOn, ← LinearMap.comp_assoc, diagAction_unitary_right,
    LinearMap.id_comp] using h

/-! ### Property (P1) and Theorem 10 for the genuine Haar moment operator

To put the moment operator in the span of the permutation operators, we extend its
commutation with unitary tensor powers to every `g^{⊗k}`. The diagonal case follows from
an identity on the unit torus. The general case uses singular value decomposition
`M = U₁ · diag(s) · U₂`, proved below as `SchurWeyl.svd_exists` from the spectral theorem
and orthonormal completion. Schur–Weyl duality then gives the required span membership. -/

/-
**Orthonormal completion of the normalized columns.** If `Nᴴ * N` is the diagonal
matrix with nonnegative real entries `D`, then the columns of `N` are pairwise orthogonal
and the `i`-th column has squared norm `D i`. Normalizing the columns with `D i ≠ 0` gives
an orthonormal family, which extends to an orthonormal basis `b` of `EuclideanSpace ℂ (Fin d)`
with `b i` equal to the normalized `i`-th column whenever `D i ≠ 0`.
-/
theorem exists_orthonormalBasis_cols (D : Fin d → ℝ) (hD : ∀ i, 0 ≤ D i)
    (N : Matrix (Fin d) (Fin d) ℂ)
    (hN : Nᴴ * N = Matrix.diagonal (fun i => (D i : ℂ))) :
    ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      ∀ i, D i ≠ 0 → ∀ j, b i j = (1 / (Real.sqrt (D i) : ℂ)) * N j i := by
  have h_orthonormal : Orthonormal ℂ (fun i : { i : Fin d // D i ≠ 0 } => WithLp.toLp 2 (fun j => (1 / Real.sqrt (D i) : ℂ) • N j i)) := by
    refine' ⟨ _, _ ⟩;
    · simp +decide [ EuclideanSpace.norm_eq ];
      intro i hi; simp +decide [ mul_pow, abs_of_nonneg ( Real.sqrt_nonneg _ ) ] ;
      have := congr_fun ( congr_fun hN i ) i; simp_all +decide [ Matrix.mul_apply, Complex.ext_iff ] ;
      simp_all +decide [ Complex.normSq, Complex.sq_norm, ← Finset.mul_sum _ _ _ ];
    · intro i j hij; simp_all +decide [ inner ] ;
      replace hN := congr_fun ( congr_fun hN i ) j; simp_all +decide [ Matrix.mul_apply, Matrix.diagonal ] ;
      convert congr_arg ( fun x : ℂ => ( Real.sqrt ( D j ) : ℂ ) ⁻¹ * ( Real.sqrt ( D i ) : ℂ ) ⁻¹ * x ) hN using 1;
      · rw [ Finset.mul_sum _ _ _ ] ; exact Finset.sum_congr rfl fun _ _ => by ring;
      · grind;
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)), ∀ i : { i : Fin d // D i ≠ 0 }, b i = WithLp.toLp 2 (fun j => (1 / Real.sqrt (D i) : ℂ) • N j i) := by
    have := @Orthonormal.exists_orthonormalBasis_extension_of_card_eq;
    contrapose! this;
    refine' ⟨ ℂ, inferInstance, EuclideanSpace ℂ ( Fin d ), inferInstance, inferInstance, _, Fin d, inferInstance, _, _ ⟩ <;> norm_num;
    · infer_instance;
    · refine' ⟨ fun i => WithLp.toLp 2 ( fun j => ( 1 / Real.sqrt ( D i ) : ℂ ) • N j i ), { i : Fin d | D i ≠ 0 }, _, _ ⟩ <;> aesop;
  exact ⟨ b, fun i hi j => by simpa using congr_fun ( congr_arg ( fun x => x.ofLp ) ( hb ⟨ i, hi ⟩ ) ) j ⟩

/-
**Spectral decomposition of `Mᴴ * M`.** As `Mᴴ * M` is Hermitian, the spectral theorem
provides a unitary `Q` and real eigenvalues `D`; positive semidefiniteness gives `D ≥ 0`.
-/
theorem svd_spectral (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℂ) (D : Fin d → ℝ),
      (∀ i, 0 ≤ D i) ∧ Qᴴ * Q = 1 ∧
        Mᴴ * M = Q * Matrix.diagonal (fun i => (D i : ℂ)) * Qᴴ := by
  have hH := Matrix.isHermitian_conjTranspose_mul_self M
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · open scoped ComplexOrder in
    exact (Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg
  · exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  · conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    rfl

/-
If `Qᴴ * Q = 1` and `Mᴴ * M = Q · diag D · Qᴴ`, then `N = M * Q` satisfies
`Nᴴ * N = diag D`.
-/
theorem conjTranspose_mul_self_of_spectral (M Q : Matrix (Fin d) (Fin d) ℂ)
    (D : Fin d → ℝ) (hQ : Qᴴ * Q = 1)
    (hA : Mᴴ * M = Q * Matrix.diagonal (fun i => (D i : ℂ)) * Qᴴ) :
    (M * Q)ᴴ * (M * Q) = Matrix.diagonal (fun i => (D i : ℂ)) := by
  convert congr_arg ( fun x => Qᴴ * x * Q ) hA using 1 <;> simp +decide [ Matrix.mul_assoc, hQ ];
  rw [ ← Matrix.mul_assoc, hQ, Matrix.one_mul ]

/-
An orthonormal basis of `EuclideanSpace ℂ (Fin d)` assembles into a unitary matrix whose
`i`-th column is the `i`-th basis vector.
-/
theorem exists_unitary_of_orthonormalBasis
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    ∃ U₁ : Matrix (Fin d) (Fin d) ℂ,
      U₁ ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ ∀ i j, U₁ j i = b i j := by
  exact ⟨(EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary (EuclideanSpace.basisFun (Fin d) ℂ) b,
    fun i j => rfl⟩

/-
With `N`, `D`, `b`, `U₁` as in the SVD construction (`Nᴴ * N = diag D`, `U₁` the matrix of
the basis `b`, and `b i` the normalized `i`-th column of `N` whenever `D i ≠ 0`), one has
`U₁ · diag(√D) = N`.
-/
theorem cols_mul_diag_sqrt (D : Fin d → ℝ) (hD : ∀ i, 0 ≤ D i)
    (N : Matrix (Fin d) (Fin d) ℂ)
    (hN : Nᴴ * N = Matrix.diagonal (fun i => (D i : ℂ)))
    (U₁ : Matrix (Fin d) (Fin d) ℂ)
    (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (hU₁ : ∀ i j, U₁ j i = b i j)
    (hb : ∀ i, D i ≠ 0 → ∀ j, b i j = (1 / (Real.sqrt (D i) : ℂ)) * N j i) :
    U₁ * Matrix.diagonal (fun i => (Real.sqrt (D i) : ℂ)) = N := by
  ext i j; by_cases hj : D j = 0 <;> simp_all +decide [ Matrix.mul_apply, Matrix.diagonal ] ;
  · replace hN := congr_fun ( congr_fun hN j ) j; simp_all +decide [ Matrix.mul_apply, Complex.ext_iff ];
    simp_all +decide [ Finset.sum_eq_zero_iff_of_nonneg, add_nonneg, mul_self_nonneg ];
    constructor <;> nlinarith only [ hN.1 i ];
  · rw [ inv_mul_eq_div, div_mul_cancel₀ _ ( Complex.ofReal_ne_zero.mpr <| ne_of_gt <| Real.sqrt_pos.mpr <| lt_of_le_of_ne ( hD j ) <| Ne.symm hj ) ]

/-
**Singular value decomposition (existence).** Every complex square matrix factors as
`U₁ · diagonal s · U₂` with `U₁, U₂` unitary and `s` a (complex) diagonal.
-/
theorem svd_exists (M : Matrix (Fin d) (Fin d) ℂ) :
    ∃ (U₁ U₂ : Matrix.unitaryGroup (Fin d) ℂ) (s : Fin d → ℂ),
      M = (U₁ : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal s *
        (U₂ : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨Q, D, hD, hQ, hA⟩ := svd_spectral M
  have hN : (M * Q)ᴴ * (M * Q) = Matrix.diagonal (fun i => (D i : ℂ)) :=
    conjTranspose_mul_self_of_spectral M Q D hQ hA
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_cols D hD (M * Q) hN
  obtain ⟨U₁, hU₁mem, hU₁⟩ := exists_unitary_of_orthonormalBasis b
  have hdiag : U₁ * Matrix.diagonal (fun i => (Real.sqrt (D i) : ℂ)) = M * Q :=
    cols_mul_diag_sqrt D hD (M * Q) hN U₁ b hU₁ hb
  have hQinv : Q * Qᴴ = 1 := mul_eq_one_comm.mp hQ
  refine ⟨⟨U₁, hU₁mem⟩, ⟨Qᴴ, ?_⟩, fun i => Real.sqrt (D i), ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hQ
  · show M = U₁ * Matrix.diagonal (fun i => (Real.sqrt (D i) : ℂ)) * Qᴴ
    rw [hdiag, Matrix.mul_assoc, hQinv, Matrix.mul_one]

/-
The diagonal action of a diagonal matrix is diagonal in the tensor basis, with entry
`∏ m, z (I m)` on the diagonal.
-/
theorem toMatrix_diagAction_diagonal (z : Fin d → ℂ) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (Matrix.diagonal z))) I J =
      if I = J then ∏ m, z (I m) else 0 := by
  convert SchurWeyl.diagAction_diagonal ( fun i => z i ) I J using 1;
  congr! 2;
  ext; simp [ LinearMap.pi];
  rw [ Pi.single_apply, Pi.single_apply ] ; aesop

/-
A diagonal matrix with unit-modulus entries is unitary.
-/
theorem diagonal_mem_unitaryGroup (z : Fin d → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  constructor;
  · ext i j; by_cases hi : i = j <;> simp_all +decide [ Matrix.mul_apply ] ;
    · simp +decide [ hi, Matrix.one_apply, diagonal ];
      simp +decide [ mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz ];
    · rw [ Finset.sum_eq_single i ] <;> aesop;
  · ext i j ; by_cases hi : i = j <;> simp_all +decide [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
    · simp +decide [ hi, Matrix.one_apply ];
    · exact Or.inr ( ite_eq_right ( Ne.symm hi ) )

/-
An equality of index-monomials `∏ m, z (I m) = ∏ m, z (J m)` holding for all arguments
on the unit torus holds for all arguments.
-/
theorem prod_eq_of_torus (I J : Fin k → Fin d)
    (h : ∀ z : Fin d → ℂ, (∀ i, ‖z i‖ = 1) → ∏ m, z (I m) = ∏ m, z (J m)) :
    ∀ z : Fin d → ℂ, ∏ m, z (I m) = ∏ m, z (J m) := by
  intro z
  by_contra h_neq
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, (Finset.univ.filter (fun m => I m = i₀)).card ≠ (Finset.univ.filter (fun m => J m = i₀)).card := by
    contrapose! h_neq;
    -- By definition of $cnt$, we can rewrite the products as $\prod_{i} z_i^{cnt_I(i)}$ and $\prod_{i} z_i^{cnt_J(i)}$.
    have h_prod_eq : (∏ m, z (I m)) = (∏ i, z i ^ (Finset.univ.filter (fun m => I m = i)).card) ∧ (∏ m, z (J m)) = (∏ i, z i ^ (Finset.univ.filter (fun m => J m = i)).card) := by
      simp +decide only [Finset.card_filter];
      simp +decide only [← Finset.prod_pow_eq_pow_sum];
      exact ⟨ by rw [ Finset.prod_comm ] ; exact Finset.prod_congr rfl fun _ _ => by aesop, by rw [ Finset.prod_comm ] ; exact Finset.prod_congr rfl fun _ _ => by aesop ⟩;
    aesop;
  -- Apply the hypothesis to the torus point `z := Function.update (fun _ => (1:ℂ)) i₀ w` for `w` with `‖w‖ = 1`.
  have h_torus : ∀ w : ℂ, ‖w‖ = 1 → w ^ (Finset.univ.filter (fun m => I m = i₀)).card = w ^ (Finset.univ.filter (fun m => J m = i₀)).card := by
    intro w hw; specialize h ( fun i => if i = i₀ then w else 1 ) ; simp_all +decide [ Finset.prod_ite ] ;
    exact h fun i => by split_ifs <;> simp +decide [ * ] ;
  -- The unit circle is infinite, so the polynomial `X ^ cnt I i₀ - X ^ cnt J i₀` has infinitely many roots, forcing `cnt I i₀ = cnt J i₀`.
  have h_inf_roots : Set.Infinite {w : ℂ | ‖w‖ = 1} := by
    intro H;
    have := H.image Complex.im;
    refine' this.not_infinite <| Set.Icc_infinite ( show -1 < 1 by norm_num ) |> Set.Infinite.mono fun x hx => _;
    exact ⟨ Complex.exp ( Complex.I * Real.arcsin x ), by simp +decide [ Complex.norm_exp ], by simp +decide [ Complex.exp_im, Real.sin_arcsin hx.1 hx.2 ] ⟩;
  have h_poly_zero : (Polynomial.X ^ (Finset.univ.filter (fun m => I m = i₀)).card - Polynomial.X ^ (Finset.univ.filter (fun m => J m = i₀)).card : Polynomial ℂ) = 0 := by
    exact Classical.not_not.1 fun h => h_inf_roots <| Set.Finite.subset ( Polynomial.roots ( Polynomial.X ^ Finset.card ( Finset.filter ( fun m => I m = i₀ ) Finset.univ ) - Polynomial.X ^ Finset.card ( Finset.filter ( fun m => J m = i₀ ) Finset.univ ) ) |> Multiset.toFinset |> Finset.finite_toSet ) fun x hx => by aesop;
  simp_all +decide [ sub_eq_zero ];
  replace h_poly_zero := congr_arg Polynomial.natDegree h_poly_zero ; aesop

/-
**Entrywise commutation.** If `X` commutes with every unitary diagonal action, then in the
tensor basis, a matrix entry of `X` can be nonzero only if the index-monomials
`∏ z (I m)` and `∏ z (J m)` agree.
-/
theorem comm_diagAction_diagonal_entry (X : Module.End ℂ (TensV d k))
    (h : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      X ∘ₗ diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) =
        diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X)
    (z : Fin d → ℂ) (I J : Fin k → Fin d) :
    LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X I J * (∏ m, z (J m)) = (∏ m, z (I m)) * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X I J := by
  by_cases hI : LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X I J = 0;
  · simp +decide [ hI ];
  · have h_prod_eq : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → ∏ m, w (I m) = ∏ m, w (J m) := by
      intro w hw; specialize h ( ⟨ Matrix.diagonal w, diagonal_mem_unitaryGroup w hw ⟩ : Matrix.unitaryGroup ( Fin d ) ℂ ) ; replace h := congr_arg ( fun f => LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) f I J ) h ; simp_all +decide [ (LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)), Matrix.mul_apply, SchurWeyl.toMatrix_diagAction_diagonal ] ;
      exact mul_left_cancel₀ hI <| by linear_combination h.symm;
    contrapose! h_prod_eq;
    exact not_forall_not.mp fun h => h_prod_eq <| by have := prod_eq_of_torus ( d := d ) ( k := k ) I J ( fun w hw => by aesop ) z; simp_all +decide [ mul_comm ] ;

/-
If `X` commutes with `g^{⊗k}` for every unitary `g`, then it commutes with the diagonal
action of *every* diagonal matrix.
-/
theorem comm_diagAction_diagonal (X : Module.End ℂ (TensV d k))
    (h : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      X ∘ₗ diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) =
        diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X)
    (z : Fin d → ℂ) :
    X ∘ₗ diagAction d k (Matrix.toLin' (Matrix.diagonal z)) =
      diagAction d k (Matrix.toLin' (Matrix.diagonal z)) ∘ₗ X := by
  have hmat : LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (Matrix.diagonal z)))
      = LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) (diagAction d k (Matrix.toLin' (Matrix.diagonal z))) * LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k) X := by
    ext I J
    simp only [Matrix.mul_apply, SchurWeyl.toMatrix_diagAction_diagonal, mul_ite, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact comm_diagAction_diagonal_entry X h z I J
  refine (LinearMap.toMatrix (tensorBasis d k) (tensorBasis d k)).injective ?_
  rw [(LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k)), (LinearMap.toMatrix_comp (tensorBasis d k) (tensorBasis d k) (tensorBasis d k))]
  exact hmat

/-
**Density of the unitary group.** If `X` commutes with `g^{⊗k}` for every *unitary*
`g`, then it commutes with `g^{⊗k}` for *every* `g`, i.e. it lies in the centralizer of
the diagonal image. Proved from `svd_exists` together with `comm_diagAction_diagonal`.
-/
theorem mem_centralizer_of_comm_unitary (X : Module.End ℂ (TensV d k))
    (h : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      X ∘ₗ diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) =
        diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X) :
    X ∈ (diagImage d k).centralizer := by
  intro Y hY
  obtain ⟨g, hg⟩ := hY
  have h_comm : X ∘ₗ diagAction d k g = diagAction d k g ∘ₗ X := by
    -- By hypothesis, we know that $X$ commutes with $diagAction d k g$ for any unitary $g$.
    have h_comm : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ), X ∘ₗ diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)) = diagAction d k (Matrix.toLin' (U : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X := by
      assumption;
    -- By hypothesis, we know that $X$ commutes with $diagAction d k g$ for any matrix $g$.
    have h_comm : ∀ (g : Matrix (Fin d) (Fin d) ℂ), X ∘ₗ diagAction d k (Matrix.toLin' g) = diagAction d k (Matrix.toLin' g) ∘ₗ X := by
      intro g
      obtain ⟨U₁, U₂, s, hg⟩ := svd_exists g;
      have h_comm_diag : X ∘ₗ diagAction d k (Matrix.toLin' (Matrix.diagonal s)) = diagAction d k (Matrix.toLin' (Matrix.diagonal s)) ∘ₗ X := by
        apply SchurWeyl.comm_diagAction_diagonal X h_comm s;
      have h_comm_diag : X ∘ₗ (diagAction d k (Matrix.toLin' (U₁ : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ diagAction d k (Matrix.toLin' (Matrix.diagonal s)) ∘ₗ diagAction d k (Matrix.toLin' (U₂ : Matrix (Fin d) (Fin d) ℂ))) = (diagAction d k (Matrix.toLin' (U₁ : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ diagAction d k (Matrix.toLin' (Matrix.diagonal s)) ∘ₗ diagAction d k (Matrix.toLin' (U₂ : Matrix (Fin d) (Fin d) ℂ))) ∘ₗ X := by
        simp_all +decide [ LinearMap.ext_iff, LinearMap.comp_assoc ];
      convert h_comm_diag using 1 <;> simp +decide [ hg, Matrix.toLin'_mul, diagAction_comp ];
      · rfl;
      · rw [ LinearMap.comp_assoc ];
    convert h_comm ( LinearMap.toMatrix ( Pi.basisFun ℂ ( Fin d ) ) ( Pi.basisFun ℂ ( Fin d ) ) g ) using 1;
    · aesop;
    · simp +decide;
  convert h_comm.symm using 1; all_goals exact hg ▸ rfl

/-- **Property (P1).** The Haar moment operator lies in the span of the permutation
operators. -/
theorem momentOp_mem_span (O : Module.End ℂ (TensV d k)) :
    momentOp O ∈ Submodule.span ℂ (permImage d k) :=
  schur_weyl.le (mem_centralizer_of_comm_unitary (momentOp O) (momentOp_comm_unitary O))

/-- **Computing moments (Theorem 10), for the genuine Haar moment operator.** The Haar
moment operator `momentOp O = 𝔼_{U∼μ_H}[U^{†⊗k} O U^{⊗k}]` is a linear combination of the
permutation operators `V_d(π)` whose coefficients `c_π` solve the Weingarten linear
system. -/
theorem weingarten_moment_haar (O : Module.End ℂ (TensV d k)) :
    ∃ c : Equiv.Perm (Fin k) → ℂ,
      momentOp O = ∑ π : Equiv.Perm (Fin k), c π • permOp d π ∧
      ∀ σ : Equiv.Perm (Fin k),
        LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ O) =
          ∑ π : Equiv.Perm (Fin k),
            c π * LinearMap.trace ℂ (TensV d k) (permOp d σ⁻¹ ∘ₗ permOp d π) :=
  weingarten_moment_decomposition_of_props O (momentOp O) (momentOp_mem_span O)
    (fun σ => momentOp_trace σ O)

end SchurWeyl

end
