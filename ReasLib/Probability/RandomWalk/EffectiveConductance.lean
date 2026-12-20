/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import ReasLib.Data.Set.MonotoneSequence
public import ReasLib.Probability.Process.Escape
public import ReasLib.Probability.RandomWalk.Conductance
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Effective conductance to infinity

The effective conductance from a starting vertex to infinity is its total outgoing
conductance times the infimum of the escape probabilities over cofinite targets that
avoid it. Each escape probability measures hitting the target before returning to the
start.

For a decreasing sequence of such targets with empty intersection, the corresponding
conductance-weighted probabilities converge to the effective conductance to infinity
when the outgoing conductance at the start is finite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type v} [MeasurableSpace Ω]

section

variable {E : Type u}

/-- A value lies in the image of the escape probabilities over cofinite targets avoiding `x₁`
exactly when it is the escape probability to some such target. -/
theorem mem_effectiveConductanceTargetValues_iff
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x₁ : E) (r : ℝ≥0∞) :
    r ∈ escapeToSetProbability P X x₁ '' {A₀ : Set E | A₀ᶜ.Finite ∧ x₁ ∉ A₀} ↔
      ∃ A₀ : Set E, A₀ᶜ.Finite ∧ x₁ ∉ A₀ ∧ r = escapeToSetProbability P X x₁ A₀ := by
  constructor
  · rintro ⟨A₀, hA₀, hrfl⟩
    exact ⟨A₀, hA₀.1, hA₀.2, hrfl.symm⟩
  · rintro ⟨A₀, hfinite, hx₁, hrfl⟩
    exact ⟨A₀, ⟨hfinite, hx₁⟩, hrfl.symm⟩

/-- The effective conductance from `x₁` to infinity is `conductance C x₁` times the infimum of
the escape probabilities to cofinite sets avoiding `x₁`. -/
@[expose] def effectiveConductanceToInfinity
    (C : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x₁ : E) : ℝ≥0∞ :=
  conductance C x₁ *
    sInf (escapeToSetProbability P X x₁ '' {A₀ : Set E | A₀ᶜ.Finite ∧ x₁ ∉ A₀})

/-- The effective conductance to infinity is the outgoing conductance times the indexed
infimum of escape probabilities over cofinite targets avoiding the starting state. -/
theorem effectiveConductanceToInfinity_eq_iInf_cofiniteTargets
    {C : E → E → ℝ≥0∞}
    {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} (x : E) :
    effectiveConductanceToInfinity C P X x =
      conductance C x *
        ⨅ A : {A : Set E // Aᶜ.Finite ∧ x ∉ A},
          escapeToSetProbability P X x A.1 := by
  unfold effectiveConductanceToInfinity
  simp only [sInf_image, iInf_subtype', Set.mem_ofPred_eq]

end

-- Proof sketch: unfold `effectiveConductanceToInfinity`; it is defined exactly as `conductance C
-- x₁` multiplied by the infimum of the escape-to-set probabilities over all cofinite subsets
-- `A₀` avoiding `x₁`.
/-- The effective conductance to infinity is the conductance at `x₁` times the infimum of the
escape probabilities toward cofinite sets not containing `x₁`. -/
theorem effectiveConductanceToInfinity_def
    {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (C : E → E → ℝ≥0∞) (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (x₁ : E) :
    effectiveConductanceToInfinity C P X x₁ =
      conductance C x₁ *
        sInf {r : ℝ≥0∞ |
          ∃ A₀ : Set E, A₀ᶜ.Finite ∧ x₁ ∉ A₀ ∧ r = escapeToSetProbability P X x₁ A₀} := by
  -- Proof comment: rewrite the infimum set from the internal admissible-target image back to the
  -- existential description.
  unfold effectiveConductanceToInfinity
  rw [show
      escapeToSetProbability P X x₁ '' {A₀ : Set E | A₀ᶜ.Finite ∧ x₁ ∉ A₀} =
        {r : ℝ≥0∞ |
          ∃ A₀ : Set E, A₀ᶜ.Finite ∧ x₁ ∉ A₀ ∧ r = escapeToSetProbability P X x₁ A₀} by
    ext r
    exact mem_effectiveConductanceTargetValues_iff P X x₁ r]

/-- If cofinite targets `A₀ n` decrease to the empty set and each avoids `x₁`, the
finite-boundary effective conductances from `x₁` to `A₀ n` converge to the effective conductance
to infinity, provided the outgoing conductance at `x₁` is finite. -/
theorem effectiveConductanceToInfinity_tendsto_of_decreasing_finite_complement
    {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
    {Ω : Type v} [MeasurableSpace Ω]
    {C : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E} {x₁ : E}
    {A₀ : ℕ → Set E}
    (hA₀ : Set.DecreasesTo A₀ (∅ : Set E))
    (hfinite : ∀ n, (A₀ n)ᶜ.Finite)
    (hx₁ : ∀ n, x₁ ∉ A₀ n)
    (hconductance : conductance C x₁ < ∞) :
    Tendsto (fun n ↦ conductance C x₁ * escapeToSetProbability P X x₁ (A₀ n)) atTop
      (nhds (effectiveConductanceToInfinity C P X x₁)) := by
  have hmono : Monotone (escapeToSetProbability P X x₁) := escapeToSetProbability_mono P X x₁
  have hInf :
      (⨅ n, escapeToSetProbability P X x₁ (A₀ n)) =
        sInf {r : ℝ≥0∞ |
          ∃ B : Set E, Bᶜ.Finite ∧ x₁ ∉ B ∧ r = escapeToSetProbability P X x₁ B} := by
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro r ⟨B, hBfinite, -, rfl⟩
      -- Every admissible target contains an exhaustion stage.
      obtain ⟨n, hn⟩ := hA₀.exists_subset_of_cofinite hBfinite
      exact le_trans (iInf_le (fun n ↦ escapeToSetProbability P X x₁ (A₀ n)) n) (hmono hn)
    · refine le_iInf fun n ↦ ?_
      -- Each stage is itself an admissible target.
      exact sInf_le ⟨A₀ n, hfinite n, hx₁ n, rfl⟩
  have hEscape :
      Tendsto (fun n ↦ escapeToSetProbability P X x₁ (A₀ n)) atTop
        (nhds (sInf {r : ℝ≥0∞ |
          ∃ B : Set E, Bᶜ.Finite ∧ x₁ ∉ B ∧ r = escapeToSetProbability P X x₁ B})) := by
    have hanti : Antitone (fun n ↦ escapeToSetProbability P X x₁ (A₀ n)) :=
      fun _ _ hmn ↦ hmono (hA₀.antitone hmn)
    -- The decreasing escape probabilities converge to their indexed infimum.
    rw [← hInf]
    exact tendsto_atTop_iInf hanti
  -- Finite outgoing conductance permits multiplication at the limit, even at zero.
  rw [effectiveConductanceToInfinity_def]
  exact ENNReal.Tendsto.const_mul hEscape (Or.inr hconductance.ne)

end ProbabilityTheory
