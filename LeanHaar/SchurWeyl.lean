/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic

import LeanHaar.TensorPower
import LeanHaar.Commutation
import LeanHaar.DCT
import LeanHaar.PermutationCentralizer

/-!
# Schur-Weyl Duality

This file proves the Schur-Weyl duality theorem: the centralizer of the diagonal
action of `End(V)` on `V^{⊗k}` equals the linear span of the permutation operators.

The proof is uniform in `d` and `k`. `PermutationCentralizer` proves the polynomial
span description of the permutation centralizer, and `DCT` proves the permutation
algebra double-centralizer theorem. This file combines them for the hard inclusion
and uses commutation for the reverse inclusion.

## Main results

* `SchurWeyl.schur_weyl` - The Schur-Weyl duality theorem

## References

* [J. Watrous, *The Theory of Quantum Information*][watrous2018]
-/

noncomputable section

open scoped TensorProduct

namespace SchurWeyl

variable {d k : ℕ}

/-! ### Easy direction -/

/-- The span of the permutation operators is contained in the diagonal centralizer
(easy direction of Schur-Weyl). -/
theorem span_permImage_subset_centralizer_diagImage :
    Submodule.span ℂ (Set.range (permOp (k := k) d)) ≤
      (Subalgebra.centralizer ℂ (Set.range (diagAction d k))).toSubmodule :=
  Submodule.span_le.mpr permImage_subset_centralizer_diagImage

/-! ### Hard direction -/

/-- The hard direction of Schur–Weyl duality, for every `d` and `k`.
The polynomial description of the permutation centralizer places an operator
commuting with the diagonal operators in the double centralizer of the permutation span;
the double-centralizer theorem then places it in the permutation span itself. -/
theorem centralizer_diagImage_subset_span_permImage :
    (Subalgebra.centralizer ℂ (Set.range (diagAction d k))).toSubmodule ≤
      Submodule.span ℂ (Set.range (permOp (k := k) d)) := by
  intro X hX
  apply double_centralizer_permImage
  intro Y hY
  have hY' : Y ∈ (Set.range (permOp (k := k) d)).centralizer :=
    Set.centralizer_subset Submodule.subset_span hY
  exact Commute.span_left (R := ℂ) hX Y
    (centralizer_permImage_subset_span_diagImage hY')

/-! ### Main theorem -/

/-- **Schur-Weyl Duality**.
The centralizer of `{g^{⊗k} | g ∈ End(V)}` in `End(V^{⊗k})` equals `Span{W_σ | σ ∈ S_k}`,
for all dimensions `d` and tensor powers `k`.

Both sides are subspaces of `Module.End ℂ (⨂[ℂ]^k (Fin d → ℂ))`: `Subalgebra.centralizer` is the
centralizer as a subalgebra, and `toSubmodule` forgets its multiplication. -/
theorem schur_weyl :
    (Subalgebra.centralizer ℂ (Set.range (diagAction d k))).toSubmodule =
      Submodule.span ℂ (Set.range (permOp (k := k) d)) :=
  le_antisymm centralizer_diagImage_subset_span_permImage
    span_permImage_subset_centralizer_diagImage

end SchurWeyl

end
