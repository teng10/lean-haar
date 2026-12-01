/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.ForPhyslib.POVM

/-!
# Haar classical-shadow reconstruction

For a sampled unitary `U` and observed outcome `b`, the POVM effect
`(POVM.unitaryBasis U).mats b` is the recorded Hermitian snapshot `U† |b⟩⟨b| U`.
Its Born probability is `(POVM.unitaryBasis U).measure ρ b`. The reconstructed
sample below is `(d + 1) U† |b⟩⟨b| U - I`; it need not be positive.

Observation59 uses the second Haar moment to prove that the Born-weighted average
of this reconstruction equals the input state.
-/

noncomputable section

namespace ClassicalShadows

/-- The reconstructed snapshot `(d + 1) U†|b⟩⟨b|U - I` for a global Haar basis measurement.
The setting and observed outcome determine the estimate; the unknown state does not. -/
def haarShadow {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (b : Fin d) :
    HermitianMat (Fin d) ℂ :=
  ((d : ℝ) + 1) • (POVM.unitaryBasis U).mats b - 1

end ClassicalShadows
