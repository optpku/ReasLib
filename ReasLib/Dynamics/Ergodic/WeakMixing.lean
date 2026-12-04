/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import ReasLib.Dynamics.Ergodic.StrongMixing
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weak mixing and ergodicity

Weak mixing requires the Cesàro averages of the absolute differences between
event correlations and the products of the event probabilities to tend to zero.
Strong mixing implies this condition by Cesàro convergence. Weak mixing forces
every invariant measurable event to have probability zero or one and therefore
implies ergodicity under measure preservation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open MeasureTheory

universe u

namespace MeasureTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A self-map is weakly mixing for a probability measure `P` if, for each pair of
measurable events, the Cesàro averages of the absolute centered correlation errors tend to zero. -/
@[expose] def IsWeaklyMixing (τ : Ω → Ω) (P : Measure Ω) [IsProbabilityMeasure P] : Prop :=
  ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (Finset.sum (Finset.range n) fun i ↦
            |P.real (A ∩ (τ^[i]) ⁻¹' B) - P.real A * P.real B|))
      Filter.atTop
      (nhds 0)

/-- Strong mixing makes the centered correlation error tend to `0`. -/
private lemma strongMixingCorrelationError_tendsto_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hstrong : IsStronglyMixing τ P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real (A ∩ (τ^[n]) ⁻¹' B) - P.real A * P.real B)
      Filter.atTop
      (nhds 0) := by
  -- Shift the strong-mixing limit by the constant correlation term so the limit becomes `0`.
  have hconst :
      Filter.Tendsto (fun _ : ℕ ↦ P.real A * P.real B) Filter.atTop (nhds (P.real A * P.real B)) :=
    tendsto_const_nhds
  simpa using (hstrong A B hA hB).sub hconst

/-- Strong mixing makes the absolute correlation error tend to `0`. -/
private lemma strongMixingAbsCorrelationError_tendsto_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hstrong : IsStronglyMixing τ P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Filter.Tendsto
      (fun n : ℕ ↦ |P.real (A ∩ (τ^[n]) ⁻¹' B) - P.real A * P.real B|)
      Filter.atTop
      (nhds 0) := by
  -- Transport the zero-limit through the continuous absolute-value map.
  exact
    (continuous_abs.tendsto' _ _ abs_zero).comp
      (strongMixingCorrelationError_tendsto_zero (P := P) hstrong hA hB)

/-- Strong mixing makes the Cesàro averages of absolute correlation
errors converge to `0`. -/
private lemma strongMixingCesaroAbsCorrelation_tendsto_zero
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hstrong : IsStronglyMixing τ P) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / (n : ℝ)) *
          (Finset.sum (Finset.range n) fun i ↦
            |P.real (A ∩ (τ^[i]) ⁻¹' B) - P.real A * P.real B|))
      Filter.atTop
      (nhds 0) := by
  -- Apply the Cesàro theorem to the convergent absolute-error sequence.
  simpa [one_div] using
    (strongMixingAbsCorrelationError_tendsto_zero (P := P) hstrong hA hB).cesaro

/-- Strong mixing implies the weak-mixing Cesàro averages. -/
theorem isWeaklyMixing_of_isStronglyMixing
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hstrong : IsStronglyMixing τ P) :
    IsWeaklyMixing τ P := by
  intro A B hA hB
  -- The Cesàro helper is exactly the weak-mixing average required below.
  exact strongMixingCesaroAbsCorrelation_tendsto_zero P hstrong hA hB

/-- Weak mixing forces every invariant measurable event to have
probability `0` or `1`. -/
theorem IsWeaklyMixing.prob_eq_zero_or_one
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hweak : IsWeaklyMixing τ P) {A : Set Ω} (hA : MeasurableSet A) (hτA : τ ⁻¹' A = A) :
    P A = 0 ∨ P A = 1 := by
  let c : ℝ := |P.real A - P.real A * P.real A|
  have hlimit_zero := hweak A A hA hA
  have hlimit_const :
      Filter.Tendsto
        (fun n : ℕ ↦
          (1 / (n : ℝ)) *
            (Finset.sum (Finset.range n) fun i ↦
              |P.real (A ∩ (τ^[i]) ⁻¹' A) - P.real A * P.real A|))
        Filter.atTop
        (nhds c) := by
    -- Once `A` is invariant, every weak-mixing average is the same constant.
    refine tendsto_atTop_of_eventually_const (i₀ := 1) ?_
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    have hfixed : Function.IsFixedPt (Set.preimage τ) A := hτA
    have hiterateA : ∀ j : ℕ, (τ^[j]) ⁻¹' A = A := by
      intro j
      exact (Function.IsFixedPt.preimage_iterate (f := τ) hfixed j).eq
    have hsum :
        Finset.sum (Finset.range n) (fun i ↦
          |P.real (A ∩ (τ^[i]) ⁻¹' A) - P.real A * P.real A|) =
          (n : ℝ) * c := by
      calc
        Finset.sum (Finset.range n) (fun i ↦
            |P.real (A ∩ (τ^[i]) ⁻¹' A) - P.real A * P.real A|) =
            Finset.sum (Finset.range n) (fun _ ↦ c) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hiterateA i]
          simp [c]
        _ = (n : ℝ) * c := by
          simp
    -- Evaluate the Cesàro average of the constant sequence explicitly.
    rw [hsum]
    field_simp [hn0]
  have hc : c = 0 := tendsto_nhds_unique hlimit_const hlimit_zero
  have hreal : P.real A = 0 ∨ P.real A = 1 := by
    -- The only roots of `x - x^2` are `0` and `1`.
    have hmul : P.real A * (1 - P.real A) = 0 := by
      have habs : P.real A - P.real A * P.real A = 0 := abs_eq_zero.mp hc
      nlinarith
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with hzero | hone
    · exact Or.inl hzero
    · exact Or.inr <| by linarith
  rcases hreal with hzero | hone
  · left
    exact (measureReal_eq_zero_iff (μ := P) (s := A)).mp hzero
  · right
    exact (ENNReal.toReal_eq_one_iff (P A)).mp (by simpa [Measure.real] using hone)

/-- Every probability-preserving system satisfying the weak-mixing
Cesàro averages is ergodic. -/
theorem ergodic_of_isWeaklyMixing
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω}
    (hτ : MeasurePreserving τ P P) (hweak : IsWeaklyMixing τ P) :
    Ergodic τ P := by
  -- Package measure preservation with the invariant-event zero-one law.
  refine { toMeasurePreserving := hτ, toPreErgodic := ?_ }
  refine ⟨?_⟩
  intro A hA hτA
  -- Weak mixing collapses every invariant event to measure `0` or `1`.
  rcases hweak.prob_eq_zero_or_one hA hτA with hA0 | hA1
  · exact Filter.eventuallyConst_set'.2 <| Or.inl <| ae_eq_empty.2 hA0
  · have hA_compl : P Aᶜ = 0 := by
      rw [measure_compl hA (measure_ne_top P A), IsProbabilityMeasure.measure_univ, hA1, tsub_self]
    exact Filter.eventuallyConst_set'.2 <| Or.inr <| ae_eq_univ.2 hA_compl

end MeasureTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A probability-preserving self-map is ergodic if its correlations for all pairs of
measurable events converge to the products of their probabilities. -/
theorem ergodic_of_isStronglyMixing
    (P : Measure Ω) [IsProbabilityMeasure P] {τ : Ω → Ω} (hτ : MeasurePreserving τ P P)
    (hstrong : IsStronglyMixing τ P) :
    Ergodic τ P := by
  have hweak : IsWeaklyMixing τ P := isWeaklyMixing_of_isStronglyMixing (P := P) hstrong
  exact ergodic_of_isWeaklyMixing (P := P) hτ hweak
