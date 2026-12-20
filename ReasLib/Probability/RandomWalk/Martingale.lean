/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic
public import ReasLib.Probability.Distributions.Rademacher
public import ReasLib.Probability.Process.Integrability

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum
import ReasLib.Probability.Martingale.Basic
import ReasLib.Probability.Martingale.PartialSum
import ReasLib.Probability.RandomWalk.FairSigns

/-!
# Martingales of the symmetric simple random walk

An integer-valued walk starting at zero with measurable positions and independent
symmetric Rademacher increments is a martingale after casting its positions to `ℝ`.
Each position is square-integrable, and its square is a submartingale. Both results
use the natural filtration of the real-valued walk.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory.SimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- A variable with the symmetric Rademacher law gives mass `1 / 2` to each of
the singleton atoms `{-1}` and `{1}`. -/
private lemma hasLaw_rademacher_preimage_singletons
    {Y : Ω → ℤ} (hY : HasLaw Y rademacherMeasure P) :
    P (Y ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹ ∧
      P (Y ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹ := by
  constructor
  · calc
      P (Y ⁻¹' {(-1 : ℤ)}) = rademacherMeasure {(-1 : ℤ)} :=
        hY.measure_eq (p := fun z ↦ z ∈ ({(-1 : ℤ)} : Set ℤ)) (measurableSet_singleton _)
      _ = (2 : ℝ≥0∞)⁻¹ := by norm_num [rademacherMeasure_apply, one_div]
  · calc
      P (Y ⁻¹' {(1 : ℤ)}) = rademacherMeasure {(1 : ℤ)} :=
        hY.measure_eq (p := fun z ↦ z ∈ ({(1 : ℤ)} : Set ℤ)) (measurableSet_singleton _)
      _ = (2 : ℝ≥0∞)⁻¹ := by norm_num [rademacherMeasure_apply, one_div]

omit [MeasurableSpace Ω] in
/-- For a walk starting at zero, the sum of its first `n` real-cast increments
equals its real-cast position at time `n`. -/
private lemma partialSum_castIncrements_eq_position (hX_zero : X 0 = 0) :
    partialSum (fun k ω ↦ ((X (k + 1) ω - X k ω : ℤ) : ℝ)) =
      fun n ω ↦ (X n ω : ℝ) := by
  funext n ω
  induction n with
  | zero => simp [partialSum_apply, hX_zero]
  | succ n ih =>
      rw [partialSum_apply] at ih
      rw [partialSum_apply, Finset.sum_range_succ, ih, Int.cast_sub, add_comm, sub_add_cancel]

/-- The square of a real-cast fair-sign increment is almost surely one, hence integrable. -/
private lemma integrable_sq_castIncrement [IsProbabilityMeasure P]
    (hX_meas : ∀ n, Measurable (X n))
    (hX_neg : ∀ n, P (X n ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (hX_pos : ∀ n, P (X n ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹)
    (n : ℕ) : Integrable (fun ω ↦ (X n ω : ℝ) ^ 2) P := by
  have hsquare : (fun ω ↦ (X n ω : ℝ) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards
      [ae_eq_negOne_or_eq_one_of_fairSigns P X hX_meas hX_neg hX_pos n] with ω hω
    rcases hω with hω | hω <;> simp [hω]
  exact (integrable_const (1 : ℝ)).congr hsquare.symm

/-- A measurable integer-valued walk starting at zero whose increments are mutually independent
and have the symmetric Rademacher law is, after casting to `ℝ`, a coordinatewise
square-integrable martingale for its natural filtration. -/
theorem squareIntegrable_martingale
    (hX_zero : X 0 = 0)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P) :
    IsSquareIntegrableProcess (fun n ω ↦ (X n ω : ℝ)) P ∧
      Martingale (fun n ω ↦ (X n ω : ℝ))
        (Filtration.natural (fun n ω ↦ (X n ω : ℝ))
          (fun n ↦ Int.cast_continuous.comp_stronglyMeasurable (hX_meas n).stronglyMeasurable))
        P := by
  -- Local instance justification (proof-local temporary data): The first increment's Rademacher law supplies the probability instance used by the fair-sign and partial-sum martingale lemmas.
  letI : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  let Δ : ℕ → Ω → ℤ := fun n ω ↦ X (n + 1) ω - X n ω
  let stepReal : ℕ → Ω → ℝ := fun n ω ↦ (Δ n ω : ℝ)
  have hΔ_meas (n : ℕ) : Measurable (Δ n) := (hX_meas (n + 1)).sub (hX_meas n)
  have hstep_meas (n : ℕ) : Measurable (stepReal n) := measurable_stepReal Δ hΔ_meas n
  have hstep_indep : iIndepFun stepReal P :=
    hX_indep.comp (fun _ z ↦ (z : ℝ)) (fun _ ↦ measurable_of_countable _)
  have hΔ_neg (n : ℕ) : P (Δ n ⁻¹' {(-1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹ :=
    (hasLaw_rademacher_preimage_singletons (hX_law n)).1
  have hΔ_pos (n : ℕ) : P (Δ n ⁻¹' {(1 : ℤ)}) = (2 : ℝ≥0∞)⁻¹ :=
    (hasLaw_rademacher_preimage_singletons (hX_law n)).2
  -- The symmetric signs are centered and bounded, and their squares are one almost surely.
  have hstep_int (n : ℕ) : Integrable (stepReal n) P :=
    integrable_stepReal_of_fairSigns P Δ hΔ_meas hΔ_neg hΔ_pos n
  have hstep_mean_zero (n : ℕ) : ∫ ω, stepReal n ω ∂P = 0 :=
    integral_stepReal_eq_zero_of_fairSigns P Δ hΔ_meas hΔ_neg hΔ_pos n
  have hstep_sq_int (n : ℕ) : Integrable (fun ω ↦ stepReal n ω ^ 2) P :=
    integrable_sq_castIncrement hΔ_meas hΔ_neg hΔ_pos n
  have hS_eq : partialSum stepReal = fun n ω ↦ (X n ω : ℝ) :=
    partialSum_castIncrements_eq_position hX_zero
  constructor
  · intro n
    have hmem : MemLp (partialSum stepReal n) 2 P :=
      (memLp_two_iff_integrable_sq
        (partialSum_measurable stepReal hstep_meas n).stronglyMeasurable.aestronglyMeasurable).2
        (integrable_sq_partialSum hstep_meas hstep_sq_int n)
    simpa only [hS_eq] using hmem
  · let ℱS := Filtration.natural (partialSum stepReal)
      (fun n ↦ (partialSum_measurable stepReal hstep_meas n).stronglyMeasurable)
    have hS_martingale : Martingale (partialSum stepReal) ℱS P :=
      martingale_partialSum_of_mean_zero hstep_meas hstep_int hstep_mean_zero hstep_indep
    have hX_martingale : Martingale (fun n ω ↦ (X n ω : ℝ)) ℱS P :=
      hS_eq ▸ hS_martingale
    exact martingale_natural_filtration hX_martingale

/-- For a measurable integer-valued walk starting at zero with mutually independent
symmetric Rademacher increments, the ordinary square of its real cast is a submartingale
for the natural filtration of the real-cast walk. -/
theorem submartingale_sq
    (hX_zero : X 0 = 0)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun (fun n ω ↦ X (n + 1) ω - X n ω) P)
    (hX_law : ∀ n, HasLaw (fun ω ↦ X (n + 1) ω - X n ω) rademacherMeasure P) :
    Submartingale (fun n ω ↦ (X n ω : ℝ) ^ 2)
      (Filtration.natural (fun n ω ↦ (X n ω : ℝ))
        (fun n ↦ Int.cast_continuous.comp_stronglyMeasurable (hX_meas n).stronglyMeasurable))
      P := by
  -- Local instance justification (proof-local temporary data): The first increment's Rademacher law supplies the probability instance for the convex absolute-power transform.
  letI : IsProbabilityMeasure P := (hX_law 0).isProbabilityMeasure
  obtain ⟨hX_sq, hX_martingale⟩ :=
    squareIntegrable_martingale hX_zero hX_meas hX_indep hX_law
  have hpow_int (n : ℕ) : Integrable (fun ω ↦ |(X n ω : ℝ)| ^ (2 : ℝ)) P := by
    have hsq_int : Integrable (fun ω ↦ (X n ω : ℝ) ^ 2) P :=
      (memLp_two_iff_integrable_sq
        (Int.cast_continuous.comp_stronglyMeasurable
          (hX_meas n).stronglyMeasurable).aestronglyMeasurable).1 (hX_sq.memLp n)
    simpa [Real.rpow_natCast, sq_abs] using hsq_int
  -- The convex absolute-power transform at exponent two is ordinary squaring.
  simpa [Real.rpow_natCast, sq_abs] using
    hX_martingale.submartingale_abs_rpow (by norm_num) hpow_int

end ProbabilityTheory.SimpleRandomWalk
