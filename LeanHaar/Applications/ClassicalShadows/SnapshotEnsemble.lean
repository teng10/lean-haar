/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic

/-!
# Finite measurement channels and the classical-shadow estimators

For explicit coefficients `w` and snapshots `S`, the measurement channel is
`M(ρ) = ∑ₓ wₓ Tr(ρ Sₓ) Sₓ`. Its inverse, when it exists, gives the state estimator
`M⁻¹(Sₓ)` and the observable estimator `Tr(O M⁻¹(Sₓ))`. The reconstruction and
observable-mean identities below follow algebraically from invertibility; they do not
assume that the trace coefficients form a probability distribution.

The two identities of Observation 58 are proved here:

* `ClassicalShadows.measurementChannel_eq_partialTrace_secondTensorMoment`: contracting
  `∑ₓ wₓ (Sₓ ⊗ Sₓ)` against `ρ` gives the measurement channel.
* `ClassicalShadows.observableEstimatorVariance_eq_thirdTensorMoment`: contracting
  `∑ₓ wₓ (Sₓ ⊗ Sₓ ⊗ Sₓ)` gives the estimator's weighted square moment; subtracting
  `Tr(Oρ)²` gives the stated square-moment difference.

These are algebraic identities over an arbitrary field. In a physical finite protocol,
`wₓ Sₓ` must be the effects of a POVM, whose Born probability on a density state is
`wₓ Tr(ρ Sₓ)`. For settings `a` sampled with probability `q a` and basis outcomes `b`,
use `w (a, b) = q a`; these coefficients need not sum to one over the combined index.
Positivity and completeness are not hypotheses of the algebraic identities below.
Only the outcome type is assumed finite. There is no finite-dimensionality assumption
on `V`; Mathlib’s algebraic trace is zero when `V` has no finite basis.

Physlib's `POVM.measure` supplies probabilities in the physical model; `Observation59`
uses their trace formula in the Haar average. The finite tensor sums here live in tensor
products of endomorphisms, whereas `SchurWeyl.momentOp` averages matrices indexed
by copy configurations. No identification between these tensor models is assumed.
-/

noncomputable section

namespace ClassicalShadows

open scoped TensorProduct

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] [Fintype ι]

variable (w : ι → 𝕜) (S : ι → Module.End 𝕜 V)

/-! ### The measurement channel -/

/-- The measurement channel `M(ρ) = ∑ₓ wₓ Tr(ρ Sₓ) Sₓ` for coefficients `w` and snapshots `S`. -/
def measurementChannel : Module.End 𝕜 V →ₗ[𝕜] Module.End 𝕜 V :=
  ∑ x, w x • ((LinearMap.trace 𝕜 V).comp (LinearMap.mulRight 𝕜 (S x))).smulRight (S x)

/-- Evaluate the finite measurement channel as its defining weighted sum. -/
@[simp] theorem measurementChannel_apply (ρ : Module.End 𝕜 V) :
    measurementChannel w S ρ = ∑ x, (w x * LinearMap.trace 𝕜 V (ρ ∘ₗ S x)) • S x := by
  simp only [measurementChannel, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    smul_smul, Module.End.mul_eq_comp]

/-- The measurement channel is symmetric for the bilinear trace pairing. -/
theorem trace_comp_measurementChannel_comm (A B : Module.End 𝕜 V) :
    LinearMap.trace 𝕜 V (A ∘ₗ measurementChannel w S B) =
      LinearMap.trace 𝕜 V (measurementChannel w S A ∘ₗ B) := by
  have htrace (A B : Module.End 𝕜 V) :
      LinearMap.trace 𝕜 V (A ∘ₗ measurementChannel w S B) =
        ∑ x, w x * LinearMap.trace 𝕜 V (B ∘ₗ S x) *
          LinearMap.trace 𝕜 V (A ∘ₗ S x) := by
    simp only [measurementChannel_apply, ← Module.End.mul_eq_comp, Finset.mul_sum,
      mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  have h := LinearMap.trace_mul_comm (R := 𝕜) (measurementChannel w S A) B
  simp only [Module.End.mul_eq_comp] at h
  rw [h, htrace, htrace]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- An invertible measurement channel has an inverse symmetric for the trace pairing. -/
theorem trace_comp_invChannel_comm (hM : Function.Bijective (measurementChannel w S))
    (A B : Module.End 𝕜 V) :
    LinearMap.trace 𝕜 V (A ∘ₗ (LinearEquiv.ofBijective (measurementChannel w S) hM).symm B) =
      LinearMap.trace 𝕜 V ((LinearEquiv.ofBijective (measurementChannel w S) hM).symm A ∘ₗ B) := by
  let M := LinearEquiv.ofBijective (measurementChannel w S) hM
  change LinearMap.trace 𝕜 V (A ∘ₗ M.symm B) = LinearMap.trace 𝕜 V (M.symm A ∘ₗ B)
  have hcancel (O : Module.End 𝕜 V) : measurementChannel w S (M.symm O) = O :=
    M.apply_symm_apply O
  calc
    LinearMap.trace 𝕜 V (A ∘ₗ M.symm B) =
        LinearMap.trace 𝕜 V
          (measurementChannel w S (M.symm A) ∘ₗ M.symm B) := by
      rw [hcancel]
    _ = LinearMap.trace 𝕜 V
        (M.symm A ∘ₗ measurementChannel w S (M.symm B)) :=
      (trace_comp_measurementChannel_comm w S _ _).symm
    _ = _ := by rw [hcancel]

/-! ### The classical-shadow estimators -/

/-- The algebraic reconstruction identity for an invertible finite measurement channel.

The coefficients need not form a probability distribution. When they are Born probabilities,
this states unbiasedness of the reconstructed state. -/
theorem sum_smul_invChannel_eq (hM : Function.Bijective (measurementChannel w S))
    (ρ : Module.End 𝕜 V) :
    ∑ x, (w x * LinearMap.trace 𝕜 V (ρ ∘ₗ S x)) •
      (LinearEquiv.ofBijective (measurementChannel w S) hM).symm (S x) = ρ := by
  calc
    _ = (LinearEquiv.ofBijective (measurementChannel w S) hM).symm (measurementChannel w S ρ) := by
      rw [measurementChannel_apply]
      simp only [map_sum, map_smul]
    _ = ρ := (LinearEquiv.ofBijective _ hM).symm_apply_apply ρ

/-- The weighted observable-estimator mean equals `Tr(Oρ)` algebraically.

This is a probabilistic mean only when the coefficients form the outcome distribution. -/
theorem sum_mul_observableEstimator_eq (hM : Function.Bijective (measurementChannel w S))
    (ρ O : Module.End 𝕜 V) :
    let M := LinearEquiv.ofBijective (measurementChannel w S) hM
    let estimate := fun x => LinearMap.trace 𝕜 V (O ∘ₗ M.symm (S x))
    ∑ x, (w x * LinearMap.trace 𝕜 V (ρ ∘ₗ S x)) * estimate x =
      LinearMap.trace 𝕜 V (O ∘ₗ ρ) := by
  dsimp only
  conv_rhs => rw [← sum_smul_invChannel_eq w S hM ρ]
  simp only [← Module.End.mul_eq_comp, Finset.mul_sum, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]

/-! ### Tensor-moment identities (Observation 58) -/

/-- **Observation 58**, first identity: apply `O ↦ Tr(ρ O)` to the first tensor factor
of the second snapshot moment to obtain the measurement channel.
`rTensor` applies the trace functional to that factor; `lid` identifies `𝕜 ⊗ End(V)` with
`End(V)` by scalar multiplication. -/
theorem measurementChannel_eq_partialTrace_secondTensorMoment (ρ : Module.End 𝕜 V) :
    measurementChannel w S ρ = TensorProduct.lid 𝕜 _
      ((((LinearMap.trace 𝕜 V).comp (LinearMap.mulLeft 𝕜 ρ)).rTensor _)
        (∑ x, w x • (S x ⊗ₜ[𝕜] S x))) := by
  simp [LinearMap.comp_apply, Module.End.mul_eq_comp, smul_smul]

/-- The estimator's weighted algebraic square moment is the third snapshot moment
paired with the three trace functionals `t ρ`, `t B`, `t B`, where
`t A O′ = Tr(A O′)` and `B = M⁻¹(O)`.

Trace symmetry of the inverse rewrites `Tr(O M⁻¹(Sₓ))` as `Tr(B Sₓ)`.
The square supplies two factors of `Sₓ`, while the coefficient `wₓ Tr(ρ Sₓ)` supplies
the third. `TensorProduct.lift` extends the product `t ρ O′ * t B Y * t B Z`
from pure tensors to the tensor moment.
This uses an algebraic square rather than an absolute square and requires no
positivity or probability normalization. -/
theorem sum_mul_observableEstimator_sq_eq (hM : Function.Bijective (measurementChannel w S))
    (ρ O : Module.End 𝕜 V) :
    let M := LinearEquiv.ofBijective (measurementChannel w S) hM
    let estimate := fun x => LinearMap.trace 𝕜 V (O ∘ₗ M.symm (S x))
    let t (A : Module.End 𝕜 V) := (LinearMap.trace 𝕜 V).comp (LinearMap.mulLeft 𝕜 A)
    let B := M.symm O
    ∑ x, (w x * LinearMap.trace 𝕜 V (ρ ∘ₗ S x)) * estimate x ^ 2 =
      TensorProduct.lift ((t ρ).smulRight (TensorProduct.lift ((t B).smulRight (t B))))
        (∑ x, w x • (S x ⊗ₜ[𝕜] (S x ⊗ₜ[𝕜] S x))) := by
  dsimp only
  simp only [map_sum, map_smul, TensorProduct.lift.tmul, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Module.End.mul_eq_comp, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_comp_invChannel_comm w S hM O (S x)]
  ring

/-- **Observation 58**, second identity: the algebraic estimator square-moment difference
is the third snapshot moment paired with `t ρ`, `t B`, `t B`, minus `Tr(O ρ)²`, where
`t A O′ = Tr(A O′)` and `B = M⁻¹(O)`. This is a probabilistic variance only with a
normalized outcome law and a real-valued estimator. -/
theorem observableEstimatorVariance_eq_thirdTensorMoment
    (hM : Function.Bijective (measurementChannel w S)) (ρ O : Module.End 𝕜 V) :
    let M := LinearEquiv.ofBijective (measurementChannel w S) hM
    let estimate := fun x => LinearMap.trace 𝕜 V (O ∘ₗ M.symm (S x))
    let t (A : Module.End 𝕜 V) := (LinearMap.trace 𝕜 V).comp (LinearMap.mulLeft 𝕜 A)
    let B := M.symm O
    (∑ x, (w x * LinearMap.trace 𝕜 V (ρ ∘ₗ S x)) * estimate x ^ 2) -
        LinearMap.trace 𝕜 V (O ∘ₗ ρ) ^ 2 =
      TensorProduct.lift ((t ρ).smulRight (TensorProduct.lift ((t B).smulRight (t B))))
        (∑ x, w x • (S x ⊗ₜ[𝕜] (S x ⊗ₜ[𝕜] S x))) -
        LinearMap.trace 𝕜 V (O ∘ₗ ρ) ^ 2 := by
  dsimp only
  rw [sum_mul_observableEstimator_sq_eq]

end ClassicalShadows
