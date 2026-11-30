/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanHaar.Circuits.HaarMoment
import LeanHaar.Circuits.LocalGate
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Independent Haar circuits

`circuitMoment q k sites` is the chronological product of the local Haar averages.
`integral_vecActOn_circuit` identifies it with the physical product-measure ensemble.
Each gate occurrence receives an independent sample, including repeated supports.
The first gate acts first: two gates give `U₁ * U₀` and moment `M₁ * M₀`.

Schedules may overlap or cover only part of the register. The interface uses one
local dimension and gate arity, with arbitrary length and copy number. All input
operators, including entangled inputs, are covered by `circuitMoment_endVec`.
-/

noncomputable section
open MeasureTheory
namespace SchurWeyl.Circuits

private theorem continuous_reverse_prod {α M : Type*} [TopologicalSpace α]
    [Monoid M] [TopologicalSpace M] [ContinuousMul M] {length : ℕ}
    (gates : Fin length → α → M) (hgates : ∀ i, Continuous (gates i)) :
    Continuous (fun samples : Fin length → α =>
      (List.ofFn (fun i => gates i (samples i))).reverse.prod) := by
  simpa only [List.map_reverse, List.map_ofFn, Function.comp_def, id_eq] using
    (continuous_list_prod (List.ofFn (id : Fin length → Fin length)).reverse
      (fun i _ => (hgates i).comp (continuous_apply i)))

section Factorization
variable {α A : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Independent operator products average to products of averages, in execution order. -/
theorem integral_reverse_prod {length : ℕ}
    (operators : Fin length → α → A)
    (hoperators : ∀ i, Continuous (operators i))
    (measures : Fin length → Measure α) [∀ i, IsFiniteMeasure (measures i)] :
    (∫ samples, (List.ofFn (fun i => operators i (samples i))).reverse.prod
      ∂Measure.pi measures) =
    (List.ofFn (fun i => ∫ sample, operators i sample ∂measures i)).reverse.prod := by
  induction length with
  | zero => simp [measureReal_def]
  | succ length ih =>
    have htail : Integrable
        (fun samples : Fin length → α =>
          (List.ofFn (fun i => operators i.succ (samples i))).reverse.prod)
        (Measure.pi (fun i => measures i.succ)) :=
      (continuous_reverse_prod _ (fun i => hoperators i.succ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfirst : Integrable (operators 0) (measures 0) :=
      (hoperators 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ samples : α × (Fin length → α),
          (List.ofFn (fun i => operators i.succ (samples.2 i))).reverse.prod * operators 0 samples.1
          ∂((measures 0).prod (Measure.pi (fun i => measures i.succ))) := by
        rw [← ((measurePreserving_piFinSuccAbove measures 0).symm).integral_comp']
        simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk,
          List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
          Fin.cons_zero, Fin.cons_succ, cast_eq]
      _ = (∫ samples : Fin length → α,
          (List.ofFn (fun i => operators i.succ (samples i))).reverse.prod
          ∂Measure.pi (fun i => measures i.succ)) *
          (∫ sample, operators 0 sample ∂measures 0) := by
        exact integral_prod_bilin (ContinuousLinearMap.mul ℂ A).flip hfirst htail
      _ = (List.ofFn (fun i => ∫ sample, operators i sample ∂measures i)).reverse.prod := by
        rw [ih _ (fun i => hoperators i.succ)]
        simp only [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton]

end Factorization

/-- A continuous representation maps the chronological sampled product. -/
private theorem map_vecActOn_reverse_prod {d k length : ℕ}
    (gates : Fin length → Matrix.unitaryGroup (Fin d) ℂ) :
    vecActOn (k := k) (List.ofFn gates).reverse.prod =
      (List.ofFn (fun i => vecActOn (k := k) (gates i))).reverse.prod := by
  have h := map_list_prod (vecActOn (d := d) (k := k)).toMonoidHom (List.ofFn gates).reverse
  simp only [List.map_reverse, List.map_ofFn, Function.comp_def] at h
  exact h

/-- The `k`-copy moment of independent Haar gates at the specified occurrences. -/
def circuitMoment {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    EuclideanSpace ℂ ((Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) →L[ℂ]
      EuclideanSpace ℂ ((Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n))) :=
  (List.ofFn (fun i =>
    ∫ U, vecActOn (k := k) (localGate q (sites i) U) ∂haarProb (q ^ s))).reverse.prod

/-- The independent product-Haar ensemble averages to the circuit moment. -/
theorem integral_vecActOn_circuit {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (∫ samples, vecActOn (k := k)
      (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s))) = circuitMoment q k sites := by
  unfold circuitMoment
  simp_rw [map_vecActOn_reverse_prod]
  exact (integral_reverse_prod _
    (fun i => vecActOn.continuous.comp (localGate q (sites i)).continuous)
    (fun _ => haarProb (q ^ s)))

/-- Appending a later circuit composes its moment on the left. -/
theorem circuitMoment_append {s n l₁ l₂ : ℕ} (q k : ℕ)
    (first : Fin l₁ → (Fin s ↪ Fin n))
    (second : Fin l₂ → (Fin s ↪ Fin n)) :
    circuitMoment q k (Fin.append first second) =
      circuitMoment q k second * circuitMoment q k first := by
  unfold circuitMoment
  have h : (fun i => ∫ U, vecActOn (k := k)
      (localGate q (Fin.append first second i) U) ∂haarProb (q ^ s)) =
      Fin.append
        (fun i => ∫ U, vecActOn (k := k) (localGate q (first i) U) ∂haarProb (q ^ s))
        (fun i => ∫ U, vecActOn (k := k) (localGate q (second i) U) ∂haarProb (q ^ s)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  rw [h]
  simp only [List.ofFn_fin_append, List.reverse_append, List.prod_append]

/-- Vectorized sampled circuits are integrable over their product Haar measure. -/
theorem integrable_vecActOn_circuit {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    Integrable (fun samples => vecActOn (k := k)
      (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod)
      (Measure.pi (fun _ : Fin length => haarProb (q ^ s))) :=
  (vecActOn.continuous.comp (continuous_reverse_prod _
    (fun i => (localGate q (sites i)).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Every independent Haar circuit fixes the output of the global Haar average. -/
theorem circuitMoment_mul_integral_vecActOn {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    circuitMoment q k sites * (∫ U, vecActOn (k := k) U ∂haarProb (q ^ n)) =
      ∫ U, vecActOn (k := k) U ∂haarProb (q ^ n) := by
  let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ n)
  let E := EuclideanSpace ℂ ((Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n)))
  change circuitMoment q k sites * H = H
  rw [← integral_vecActOn_circuit]
  calc
    _ = ∫ samples, vecActOn (k := k)
        (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod * H
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) :=
      ((show (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) from
        (ContinuousLinearMap.compL ℂ _ _ _).flip H).integral_comp_comm
          (integrable_vecActOn_circuit q k sites)).symm
    _ = H := by
      dsimp only [H]
      simp only [(vecActOn (d := q ^ n) (k := k)).mul_integral_eq (haarProb (q ^ n))]
      simp

/-- Global Haar averaging absorbs every independent Haar circuit. -/
theorem integral_vecActOn_mul_circuitMoment {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (∫ U, vecActOn (k := k) U ∂haarProb (q ^ n)) * circuitMoment q k sites =
      ∫ U, vecActOn (k := k) U ∂haarProb (q ^ n) := by
  let H := ∫ U, vecActOn (k := k) U ∂haarProb (q ^ n)
  let E := EuclideanSpace ℂ ((Fin k → Fin (q ^ n)) × (Fin k → Fin (q ^ n)))
  change H * circuitMoment q k sites = H
  rw [← integral_vecActOn_circuit]
  calc
    _ = ∫ samples, H * vecActOn (k := k)
        (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) :=
      ((show (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) from
        ContinuousLinearMap.compL ℂ _ _ _ H).integral_comp_comm
          (integrable_vecActOn_circuit q k sites)).symm
    _ = H := by
      dsimp only [H]
      simp only [(vecActOn (d := q ^ n) (k := k)).integral_mul_eq (haarProb (q ^ n))]
      simp

private theorem adjoint_reverse_prod {d k length : ℕ}
    (gates : Fin length →
      (EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)) →L[ℂ]
        EuclideanSpace ℂ ((Fin k → Fin d) × (Fin k → Fin d)))) :
    ((List.ofFn gates).reverse.prod).adjoint =
      (List.ofFn (fun i => (gates i.rev).adjoint)).reverse.prod := by
  induction length with
  | zero => exact ContinuousLinearMap.adjoint_one
  | succ length ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
      List.reverse_singleton, List.prod_append, List.prod_singleton]
    simp only [Fin.rev_last, Fin.rev_castSucc]
    rw [ih]
    rfl

/-- Reversing the schedule gives the adjoint circuit moment. -/
theorem circuitMoment_adjoint {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (circuitMoment q k sites).adjoint = circuitMoment q k (fun i => sites i.rev) := by
  unfold circuitMoment
  rw [adjoint_reverse_prod]
  simp only [integral_vecActOn_comp_adjoint]

/-- The ensemble formula holds on any input operator, including entangled inputs. -/
theorem circuitMoment_endVec {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) (X : Module.End ℂ (TensV (q ^ n) k)) :
    circuitMoment q k sites (endVec X) =
      ∫ samples, endVec (actOn X
        (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod)
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  rw [← integral_vecActOn_circuit,
    ContinuousLinearMap.integral_apply (integrable_vecActOn_circuit q k sites)]
  simp only [vecActOn_endVec]

/-- Scalar matrix entries of the circuit ensemble are entries of its vectorized moment. -/
theorem circuitMoment_endVec_apply {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) (X : Module.End ℂ (TensV (q ^ n) k))
    (i j : Fin k → Fin (q ^ n)) :
    circuitMoment q k sites (endVec X) (i, j) =
      ∫ samples, toEndMatrix (q ^ n) k (actOn X
        (List.ofFn (fun a => localGate q (sites a) (samples a))).reverse.prod) i j
        ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s)) := by
  have hi := integrable_vecActOn_circuit q k sites
  have hx : Integrable (fun samples => endVec (actOn X
      (List.ofFn (fun a => localGate q (sites a) (samples a))).reverse.prod))
      (Measure.pi (fun _ : Fin length => haarProb (q ^ s))) := by
    simpa only [ContinuousLinearMap.apply_apply, vecActOn_endVec] using
      ((ContinuousLinearMap.apply ℂ _ (endVec X)).integrable_comp hi)
  rw [circuitMoment_endVec]
  exact ((EuclideanSpace.proj (i, j)).integral_comp_comm hx).symm

/-- Averaging inverse circuit conjugations gives the adjoint moment. -/
theorem integral_vecActOn_star_circuit {s n length : ℕ} (q k : ℕ)
    (sites : Fin length → (Fin s ↪ Fin n)) :
    (∫ samples, vecActOn (k := k) (star
      (List.ofFn (fun i => localGate q (sites i) (samples i))).reverse.prod)
      ∂Measure.pi (fun _ : Fin length => haarProb (q ^ s))) =
      (circuitMoment q k sites).adjoint := by
  rw [← integral_vecActOn_circuit,
    adjoint_integral_vecActOn (integrable_vecActOn_circuit q k sites)]

end SchurWeyl.Circuits
