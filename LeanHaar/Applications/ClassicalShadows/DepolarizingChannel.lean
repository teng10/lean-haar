/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Solving the isotropic channel equation

The equation `Y = (Tr(X) I + X)/(δ + 1)` is equivalent to
`X = (δ + 1) Y - Tr(Y) I`, provided `Tr(I) = δ` and `δ + 1 ≠ 0`.

Observation 59 first evaluates the actual Haar measurement channel, then applies
the two directions of this equivalence to prove its inverse formulas. This file
contains the algebraic calculation over an arbitrary field; it defines no channel.
-/

noncomputable section

namespace LinearMap

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- Solve the trace-plus-identity equation: `Y = (Tr(X) I + X)/(δ + 1)` exactly
when `X = (δ + 1) Y - Tr(Y) I`. The dimension input is `Tr(I) = δ`. -/
theorem trace_add_id_inverse_iff (δ : 𝕜)
    (hδ : trace 𝕜 V (id : Module.End 𝕜 V) = δ) (hδ1 : δ + 1 ≠ 0)
    (X Y : Module.End 𝕜 V) :
    Y = (δ + 1)⁻¹ • (trace 𝕜 V X • id + X) ↔
      X = (δ + 1) • Y - trace 𝕜 V Y • id := by
  constructor
  · rintro rfl
    have ht : trace 𝕜 V ((δ + 1)⁻¹ • (trace 𝕜 V X • id + X)) = trace 𝕜 V X := by
      simp only [map_smul, map_add, hδ, smul_eq_mul]
      calc
        _ = (δ + 1)⁻¹ * ((δ + 1) * trace 𝕜 V X) := by ring
        _ = trace 𝕜 V X := by rw [← mul_assoc, inv_mul_cancel₀ hδ1, one_mul]
    rw [ht, smul_inv_smul₀ hδ1, add_sub_cancel_left]
  · intro hX
    have ht : trace 𝕜 V X = trace 𝕜 V Y := by
      rw [hX]
      simp only [map_sub, map_smul, hδ]
      ring
    rw [ht, hX, ← add_sub_assoc, add_sub_cancel_left, inv_smul_smul₀ hδ1]

end LinearMap
