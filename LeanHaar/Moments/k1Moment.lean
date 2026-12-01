import LeanHaar.Moment

/-!
# Example: Computing moments for k = 1

We seek to use Antonio's notes to write an expression for the first order moment of the Haar measure.
-/

open SchurWeyl

variable (d : ℕ)

/-- `Equiv.Perm (Fin 1)` is a subsingleton, so a sum over it is just its value at `1`. -/
private lemma sum_perm_k1 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 1) → M) :
    ∑ π, f π = f 1 :=
  Fintype.sum_subsingleton f 1

/-- The moment of a single operator O for tensor power k = 1 is Tr(O) / d • Id.-/
theorem k1_moment [NeZero d] (O : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ) :
    momentChannel 1 (haarProb d) O = (O.trace / (d : ℂ)) • 1 := by
  obtain ⟨c, hmoment, hperm⟩ := weingarten_momentChannel_haar 1 O
  specialize hperm 1
  -- Both sums collapse to their `π = 1` term, and the permutation matrix is identity.
  have hP : Matrix.permMatrixHom ((1 : Equiv.Perm (Fin 1)).arrowCongr
      (Equiv.refl (Fin d))) = (1 : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ) :=
    map_one Matrix.permMatrixHom
  simp only [sum_perm_k1, inv_one, weingartenGram_eq_trace_permMatrix, hP,
    Matrix.one_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin, pow_one]
    at hmoment hperm
  -- `NeZero d` gives `(d : ℂ) ≠ 0`, so `c 1 * d / d = c 1`.
  rw [hmoment, hperm, mul_div_cancel_right₀ (c 1) (NeZero.natCast_ne d ℂ)]
