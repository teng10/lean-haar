import LeanHaar.Applications.MagicMonotone.HaarLayers
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Deferred MagicMonotone regression tests

These application tests were extracted unchanged from the active circuit tests.
Restore the application before including this file in the test library.
-/

noncomputable section

open MeasureTheory SchurWeyl SchurWeyl.Circuits

namespace LeanHaarTest

local notation "pairingA" => (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4)
local notation "pairingB" => Equiv.trans pairingA (finRotate 4)
local notation "sitesA" => (fun g : Fin 2 =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2)) (Equiv.toEmbedding pairingA))
local notation "sitesB" => (fun g : Fin 2 =>
  Function.Embedding.trans (Function.Embedding.sectR g (Fin 2)) (Equiv.toEmbedding pairingB))


-- Each sample acts on its stated ordered pair, in the register's actual bit coordinates.
theorem layerUnitaryAEntries
    (p : Matrix.unitaryGroup (Fin 4) ℂ × Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin 4 → Fin 2) :
    MagicMonotone.layerUnitaryA p (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      p.1 (finFunctionFinEquiv ![x 0, x 1]) (finFunctionFinEquiv ![y 0, y 1]) *
        p.2 (finFunctionFinEquiv ![x 2, x 3]) (finFunctionFinEquiv ![y 2, y 3]) := by
  have hcover (i : Fin 4) : ∃ g, i ∈ Set.range (sitesA g) :=
    ⟨(Equiv.symm pairingA i).1, (Equiv.symm pairingA i).2, Equiv.apply_symm_apply pairingA i⟩
  have h := placed_product_apply_of_disjoint 2 sitesA
    (pairwise_disjoint_sites pairingA) ![p.1, p.2] x y
  rw [ite_eq_left (fun i hi => absurd (hcover i).choose_spec (hi _)), mul_one,
    Fin.prod_univ_two] at h
  have hread (z : Fin 4 → Fin 2) :
      z ∘ sitesA 0 = ![z 0, z 1] ∧ z ∘ sitesA 1 = ![z 2, z 3] := by
    constructor <;> funext a <;> fin_cases a <;> rfl
  simpa only [MagicMonotone.layerUnitaryA, List.ofFn_succ, List.ofFn_zero,
    List.reverse_cons, List.reverse_nil, List.prod_append, List.prod_singleton,
    List.prod_nil, one_mul, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hread x).1, (hread x).2, (hread y).1, (hread y).2] using h

-- The second sample reads the periodic pair as `(3,0)`, preserving its input order.
theorem layerUnitaryBEntries
    (p : Matrix.unitaryGroup (Fin 4) ℂ × Matrix.unitaryGroup (Fin 4) ℂ)
    (x y : Fin 4 → Fin 2) :
    MagicMonotone.layerUnitaryB p (finFunctionFinEquiv x) (finFunctionFinEquiv y) =
      p.1 (finFunctionFinEquiv ![x 1, x 2]) (finFunctionFinEquiv ![y 1, y 2]) *
        p.2 (finFunctionFinEquiv ![x 3, x 0]) (finFunctionFinEquiv ![y 3, y 0]) := by
  have hcover (i : Fin 4) : ∃ g, i ∈ Set.range (sitesB g) :=
    ⟨(Equiv.symm pairingB i).1, (Equiv.symm pairingB i).2, Equiv.apply_symm_apply pairingB i⟩
  have h := placed_product_apply_of_disjoint 2 sitesB
    (pairwise_disjoint_sites pairingB) ![p.1, p.2] x y
  rw [ite_eq_left (fun i hi => absurd (hcover i).choose_spec (hi _)), mul_one,
    Fin.prod_univ_two] at h
  have hread (z : Fin 4 → Fin 2) :
      z ∘ sitesB 0 = ![z 1, z 2] ∧ z ∘ sitesB 1 = ![z 3, z 0] := by
    constructor <;> funext a <;> fin_cases a <;> rfl
  simpa only [MagicMonotone.layerUnitaryB, List.ofFn_succ, List.ofFn_zero,
    List.reverse_cons, List.reverse_nil, List.prod_append, List.prod_singleton,
    List.prod_nil, one_mul, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hread x).1, (hread x).2, (hread y).1, (hread y).2] using h

end LeanHaarTest

/-- info: 'MagicMonotone.twoLayerMoment_eq_circuitMoment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms MagicMonotone.twoLayerMoment_eq_circuitMoment
