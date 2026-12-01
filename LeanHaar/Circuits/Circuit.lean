/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.HaarMoment
import LeanHaar.Circuits.LocalGate

/-!
# Independent Haar circuits

`circuitChannel q k sites` is the product of the local Haar channels in schedule order.
`momentChannel_circuit` identifies it with the physical product-measure ensemble.
Each gate occurrence receives an independent sample, including repeated supports.
The first physical gate acts first: two gates give `U₁ * U₀` and Heisenberg channel `Φ₀ * Φ₁`.

Schedules may overlap or cover only part of the register. The interface uses one
local dimension and gate arity, with arbitrary length and copy number. Input
matrices need not be tensor products. The channel is completely positive, unital
and trace preserving; reversing the schedule gives its trace dual.
-/

noncomputable section
open MeasureTheory
open scoped Matrix
namespace SchurWeyl.Circuits

/-- The `k`-copy Heisenberg channel of independent Haar gates in schedule order.
Each occurrence has a separate sample, including repeated or overlapping supports. -/
def circuitChannel {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    MatrixMap (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ :=
  (List.ofFn fun i =>
    momentChannel k ((haarProb (q ^ s)).map (localGate q (sites i)))).prod

/-- The product-Haar ensemble has this channel. Gates are listed in physical order,
so the sampled unitary is `Uₙ₋₁ ⋯ U₀` and the channel is `Φ₀ ⋯ Φₙ₋₁`. -/
theorem momentChannel_circuit {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    momentChannel k ((Measure.pi (fun _ : Fin length => haarProb (q ^ s))).map
      (fun samples => (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod)) =
      circuitChannel q k sites :=
  momentChannel_pi k _ _ (fun i => (localGate q (sites i)).continuous.measurable)

private theorem continuous_circuit {s n length : ℕ} (q : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    Continuous (fun samples : Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ =>
      (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod) := by
  simpa only [List.map_reverse, List.map_ofFn, Function.comp_def, id_eq] using
    (continuous_list_prod (List.ofFn (id : Fin length → Fin length)).reverse
      (fun i _ => (show Continuous (localGate q (sites i)) from
        (localGate q (sites i)).continuous).comp (continuous_apply i)))

/-- Every independent Haar circuit is completely positive. -/
theorem circuitChannel_isCompletelyPositive {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (circuitChannel q k sites).IsCompletelyPositive := by
  rw [← momentChannel_circuit]
  exact momentChannel_isCompletelyPositive _ _

/-- Every independent Haar circuit preserves the identity matrix. -/
theorem circuitChannel_one {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    circuitChannel q k sites 1 = 1 := by
  rw [← momentChannel_circuit]
  exact momentChannel_one _ _

/-- Every independent Haar circuit preserves trace. -/
theorem circuitChannel_isTracePreserving {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (circuitChannel q k sites).IsTracePreserving := by
  rw [← momentChannel_circuit]
  exact momentChannel_isTracePreserving _ _

/-- Appending a later physical circuit composes its Heisenberg channel on the right. -/
theorem circuitChannel_append {s n l₁ l₂ : ℕ} (q k : ℕ)
    (first : Fin l₁ → (Fin s ↪ Fin n)) (second : Fin l₂ → (Fin s ↪ Fin n)) :
    circuitChannel q k (Fin.append first second) =
      circuitChannel q k first * circuitChannel q k second := by
  unfold circuitChannel
  have h : (fun i => momentChannel k
      ((haarProb (q ^ s)).map (localGate q (Fin.append first second i)))) =
      Fin.append
        (fun i => momentChannel k ((haarProb (q ^ s)).map (localGate q (first i))))
        (fun i => momentChannel k ((haarProb (q ^ s)).map (localGate q (second i)))) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  rw [h]
  simp only [List.ofFn_fin_append, List.prod_append]

/-- A circuit fixes the output of the full-register Haar channel. -/
theorem circuitChannel_mul_haar {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    circuitChannel q k sites * momentChannel k (haarProb (q ^ n)) =
      momentChannel k (haarProb (q ^ n)) := by
  rw [← momentChannel_circuit]
  exact momentChannel_mul_haar _ _

/-- The full-register Haar channel absorbs a circuit on its input. -/
theorem haar_mul_circuitChannel {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    momentChannel k (haarProb (q ^ n)) * circuitChannel q k sites =
      momentChannel k (haarProb (q ^ n)) := by
  rw [← momentChannel_circuit]
  exact momentChannel_haar_mul _ _

/-- Each matrix entry of the circuit channel is the corresponding product-Haar integral.
The input is an arbitrary matrix on all copies, with no factorization assumption. -/
theorem circuitChannel_apply_entry {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n))
    (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ)
    (I J : Fin k → Fin (q ^ n)) :
    circuitChannel q k sites X I J =
      ∫ samples,
        let U := (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => U.val)
        (Vᴴ * X * V) I J
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  rw [← momentChannel_circuit, momentChannel_map _ _ _ (continuous_circuit q sites).measurable]
  simp only [Matrix.conjTranspose_piProd, Matrix.star_eq_conjTranspose]

open scoped Matrix.Norms.L2Operator in
/-- The independent-sampling formula holds on every input matrix, including entangled
inputs, as an equality of matrices rather than a vectorized representation. -/
theorem circuitChannel_apply {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n))
    (X : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ) :
    circuitChannel q k sites X =
      ∫ samples,
        let U := (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod
        let V := Matrix.piProd (fun _ : Fin k => U.val)
        Vᴴ * X * V
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  have hc : Continuous fun U : Matrix.unitaryGroup (Fin (q ^ n)) ℂ =>
      (Matrix.piProd (fun _ : Fin k => U.val))ᴴ * X *
        Matrix.piProd (fun _ : Fin k => U.val) := by
    simpa only [Matrix.conjTranspose_piProd, Matrix.star_eq_conjTranspose] using
      continuous_conj_tensorPower k X
  have hi := (hc.comp (continuous_circuit q sites)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
    (μ := Measure.pi (fun _ : Fin length => haarProb (q ^ s)))
  ext I J
  rw [circuitChannel_apply_entry]
  let L : Matrix (Fin k → Fin (q ^ n)) (Fin k → Fin (q ^ n)) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ I J)
  exact L.integral_comp_comm hi

private theorem ofFn_rev_reverse {α : Type*} {length : ℕ} (f : Fin length → α) :
    (List.ofFn fun i => f i.rev).reverse = List.ofFn f := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.ofFn_succ]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih (fun i => f i.succ)]
    rfl

/-- Inverting the sampled unitary reverses the schedule: independent Haar gates
have the same law as their inverses. This is the trace dual of the circuit channel. -/
theorem dual_circuitChannel {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    MatrixMap.dual (circuitChannel q k sites) =
      circuitChannel q k (fun i => sites i.rev) := by
  let μ := Measure.pi (fun _ : Fin length => haarProb (q ^ s))
  let reverseSamples : (Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) →
      (Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) := fun samples i => samples i.rev
  have hreverse : MeasurePreserving reverseSamples μ μ := by
    have he : (MeasurableEquiv.piCongrLeft
        (fun _ : Fin length => Matrix.unitaryGroup (Fin (q ^ s)) ℂ) Fin.revPerm :
          (Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ) →
            (Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ)) = reverseSamples := by
      funext samples i
      simpa [reverseSamples] using
        MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : Fin length => Matrix.unitaryGroup (Fin (q ^ s)) ℂ)
          Fin.revPerm samples i.rev
    rw [← he]
    exact measurePreserving_piCongrLeft (fun _ : Fin length => haarProb (q ^ s)) Fin.revPerm
  have hinv : MeasurePreserving (fun samples i => (samples i.rev)⁻¹) μ μ :=
    (Measure.measurePreserving_inv μ).comp hreverse
  rw [← momentChannel_circuit, dual_momentChannel, ← momentChannel_circuit]
  apply momentChannel_congr
  rw [Measure.map_map continuous_star.measurable (continuous_circuit q sites).measurable]
  let Ω := Fin length → Matrix.unitaryGroup (Fin (q ^ s)) ℂ
  have h : star ∘ (fun samples : Ω =>
      (List.ofFn fun i => localGate q (sites i) (samples i)).reverse.prod) =
      (fun samples : Ω => (List.ofFn fun i => localGate q (sites i.rev) (samples i)).reverse.prod) ∘
        (fun samples : Ω => fun i => (samples i.rev)⁻¹) := by
    funext samples
    simp only [Function.comp_apply, Unitary.star_eq_inv', List.prod_inv_reverse,
      List.map_reverse, List.reverse_reverse, List.map_ofFn, Function.comp_def, map_inv]
    exact congrArg List.prod (ofFn_rev_reverse
      (fun i => (localGate q (sites i) (samples i))⁻¹)).symm
  rw [h, ← Measure.map_map (continuous_circuit q (fun i => sites i.rev)).measurable
    hinv.measurable, hinv.map_eq]

end SchurWeyl.Circuits
