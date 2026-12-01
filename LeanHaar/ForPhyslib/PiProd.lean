/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QuantumInfo.ForMathlib.Matrix

/-!
# Algebra of finite tensor products of matrices

Physlib's `Matrix.piProd A` represents `⊗ᵢ Aᵢ` on configurations `I : ∀ i, n i`:
its `(I, J)` entry is `∏ i, A i (I i) (J i)`. The following identities express
factorwise multiplication, the identity, and conjugate transpose.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] {n : ι → Type*} {R : Type*}

/-- Tensor products multiply factorwise: `⊗ᵢ (Aᵢ Bᵢ) = (⊗ᵢ Aᵢ)(⊗ᵢ Bᵢ)`. -/
theorem piProd_mul [DecidableEq ι] [∀ i, Fintype (n i)] [CommSemiring R]
    (A B : ∀ i, Matrix (n i) (n i) R) :
    piProd (fun i => A i * B i) = piProd A * piProd B := by
  ext I J
  simp only [Matrix.mul_apply, piProd, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib]

/-- The tensor product of identity matrices is the identity on configurations. -/
@[simp] theorem piProd_one [∀ i, DecidableEq (n i)] [CommSemiring R] :
    (piProd fun i => (1 : Matrix (n i) (n i) R)) = 1 := by
  classical
  ext I J
  by_cases h : I = J
  · subst h
    simp [piProd]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [piProd, Matrix.of_apply, Matrix.one_apply, h, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h' => False.elim (hi h'))

/-- Conjugate transpose acts on each factor: `(⊗ᵢ Aᵢ)† = ⊗ᵢ Aᵢ†`. -/
@[simp] theorem conjTranspose_piProd [CommMonoid R] [StarMul R]
    (A : ∀ i, Matrix (n i) (n i) R) :
    (piProd A).conjTranspose = piProd fun i => (A i).conjTranspose := by
  ext I J
  simp [piProd, Matrix.conjTranspose_apply, star_prod]

end Matrix
