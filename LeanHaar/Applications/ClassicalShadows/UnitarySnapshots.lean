/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Haar
import LeanHaar.TensorPower
import LeanHaar.TensorPower.Trace
import LeanHaar.ForPhyslib.POVM

/-!
# The physical ensemble of Haar-random unitary snapshots

This file introduces the snapshots `U† |b⟩⟨b| U` actually recorded by the classical-shadow
experiment on `ℂ^d`, relates their tensor powers to the unitary conjugation orbit used by the
Haar moment operator of the framework, and defines the reconstructed estimator
`haarShadow`. These definitions precede their elementary projector, Born-rule, and orbit
lemmas. Observation59 applies `k2_moment` to evaluate the summed second moment and prove
the expected-snapshot formula and `haarShadow_unbiased`.

The physical protocol follows Huang, Kueng, and Preskill,
[Predicting Many Properties of a Quantum System from Very Few Measurements](
https://arxiv.org/abs/2002.08953), *Nature Physics* 16, 1050–1057 (2020).

## Main definitions

* `ClassicalShadows.unitarySnapshot`: the physical snapshot `U† |b⟩⟨b| U`.
* `ClassicalShadows.haarShadow`: the reconstructed Hermitian sample `(d + 1) S(U,b) - I`.
  It depends only on the recorded unitary and outcome and need not be positive.

## Main results

* `ClassicalShadows.measure_unitaryBasis`: Physlib's outcome probability equals the
  trace coefficient of the recorded snapshot.
* `ClassicalShadows.diagAction_unitarySnapshot`: `(U† |b⟩⟨b| U)^{⊗k}` is the point of the
  conjugation orbit of `(|b⟩⟨b|)^{⊗k}` at the parameter `U`.

The evaluated theorem `ClassicalShadows.unitarySnapshotMoment_two` belongs to Observation59;
this module does not import a computed Haar-moment formula.
-/

noncomputable section

namespace ClassicalShadows

open SchurWeyl MeasureTheory

/-! ### Protocol definitions -/

/-- The recorded snapshot, represented as an endomorphism of the Physlib POVM effect. -/
def unitarySnapshot {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) :
    Module.End ℂ (Fin d → ℂ) :=
  Matrix.toLin' ((POVM.unitaryBasis U).mats b).mat

/-- The reconstructed snapshot `(d + 1) U†|b⟩⟨b|U - I` for a global Haar basis measurement.
The setting and observed outcome determine the estimate; the unknown state does not. -/
def haarShadow {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) :
    HermitianMat (Fin d) ℂ :=
  ((d : ℝ) + 1) • (POVM.unitaryBasis U).mats b - 1

/-! ### Elementary projector and orbit identities -/

/-- With the identity unitary, the snapshot is the computational-basis projector. -/
@[simp] theorem unitarySnapshot_one {d : ℕ} (b : Fin d) :
    unitarySnapshot 1 b =
      Matrix.toLin' (Matrix.single b b 1) := by
  simp [unitarySnapshot, POVM.unitaryBasis_mats_mat]

/-- Each unrotated snapshot has trace one. -/
@[simp] theorem trace_unitarySnapshot_one {d : ℕ} (b : Fin d) :
    LinearMap.trace ℂ (Fin d → ℂ)
      (unitarySnapshot 1 b) = 1 := by
  rw [unitarySnapshot_one, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d))]
  simp [Matrix.trace]

/-- Each unrotated snapshot is idempotent. -/
@[simp] theorem unitarySnapshot_one_comp_self {d : ℕ} (b : Fin d) :
    unitarySnapshot 1 b ∘ₗ
      unitarySnapshot 1 b =
      unitarySnapshot 1 b := by
  rw [unitarySnapshot_one, ← Matrix.toLin'_mul, Matrix.single_mul_single_same, one_mul]

/-- The endomorphism snapshot has the matrix of the Physlib POVM effect. -/
@[simp] theorem toMatrix'_unitarySnapshot {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) :
    LinearMap.toMatrix' (unitarySnapshot U b) = ((POVM.unitaryBasis U).mats b).mat := by
  rw [unitarySnapshot, LinearMap.toMatrix'_toLin']

/-- Physlib's probability for the rotated-basis measurement is the snapshot's Born trace.
Nonnegativity and normalization are supplied by `POVM.measure` and `MState`. -/
theorem measure_unitaryBasis {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : MState (Fin d)) (b : Fin d) :
    (((POVM.unitaryBasis U).measure ρ b : ℝ) : ℂ) =
      LinearMap.trace ℂ (Fin d → ℂ) (Matrix.toLin' ρ.m ∘ₗ unitarySnapshot U b) := by
  rw [POVM.measure_eq_trace, ← trace_toMatrix', LinearMap.toMatrix'_comp, toMatrix'_unitarySnapshot,
    LinearMap.toMatrix'_toLin']

/-- Taking tensor powers commutes with forming the physical snapshot: the tensor power
`(U† |b⟩⟨b| U)^{⊗k}` is the point of the conjugation orbit of `(|b⟩⟨b|)^{⊗k}` at the
parameter `U`. Use explicit rewriting: the right side contains another snapshot at `1`,
so this identity is not suitable for forward `simp_rw`. -/
theorem diagAction_unitarySnapshot {d k : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) :
    diagAction d k (unitarySnapshot U b) =
      actOn (diagAction d k (unitarySnapshot 1 b)) U := by
  rw [unitarySnapshot_one]
  simp only [unitarySnapshot, POVM.unitaryBasis_mats_mat]
  rw [actOn, diagAction_comp, diagAction_comp]
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, Matrix.mul_assoc]

end ClassicalShadows
