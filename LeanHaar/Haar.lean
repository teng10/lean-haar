/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Aesop
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import LeanHaar.TensorPower.Matrix

/-!
# Haar measure and unitary density

`haarProb d` is the normalized Haar measure on the compact unitary group `U(d)`.
It is invariant under left and right translation and inversion; continuous scalar
functions are integrable.

The second part proves `mem_centralizer_of_comm_unitary`: an operator commuting
with every unitary tensor power commutes with every endomorphism tensor power.
The proof combines a diagonal-torus argument with singular value decomposition.
`LeanHaar.Moment` uses this result with Schur–Weyl duality to characterize the
matrix Haar average. This measure and density foundation uses only Mathlib.
-/

noncomputable section

open scoped TensorProduct Matrix
open Matrix MeasureTheory Topology

namespace SchurWeyl

/-! ### Compactness of the unitary group -/

/-- The unitary group is a closed subset of the space of matrices contained in the
compact "polydisc" of matrices with entries of norm `≤ 1`; hence it is compact. -/
theorem isCompact_unitaryGroup (d : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) := by
  have h_unitary_closed : IsClosed (Matrix.unitaryGroup (Fin d) ℂ : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isClosed_unitary
  refine IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ =>
      Set.pi Set.univ fun _ => Metric.closedBall ( 0 : ℂ ) 1) ?_ h_unitary_closed ?_
  · exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ProperSpace.isCompact_closedBall _ _
  · exact fun M hM => fun i _ j _ => mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hM i j)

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

variable {d k : ℕ}

/-! ### From unitary commutation to the full diagonal centralizer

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
theorem comm_diagAction_diagonal_entry (X : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)))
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
theorem comm_diagAction_diagonal (X : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)))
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
theorem mem_centralizer_of_comm_unitary (X : Module.End ℂ (TensorPower ℂ k (Fin d → ℂ)))
    (h : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
      X ∘ₗ diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) =
        diagAction d k (Matrix.toLin' (W : Matrix (Fin d) (Fin d) ℂ)) ∘ₗ X) :
    X ∈ (Set.range (diagAction d k)).centralizer := by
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


end SchurWeyl

end
