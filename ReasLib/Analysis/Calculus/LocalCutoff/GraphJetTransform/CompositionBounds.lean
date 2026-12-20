/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.UniformRemainderCertificate
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Uniform bounds for sums over compositions

A composition of `r` with a block of size greater than one has at most
`r - 1` blocks. The module combines termwise norm bounds for compositions
with fewer than `r - 1` blocks and those with exactly `r - 1` blocks.
Finiteness gives one neighborhood of zero on which the sum is bounded
uniformly over the parameter set. Bounds proportional to `‖t‖` give a
bound of the same form for the whole sum.
-/

public section

open scoped BigOperators Topology
open Filter

universe u v

namespace Composition

/-- A composition of `r` other than the all-ones composition has fewer
than `r - 1` blocks or exactly `r - 1` blocks. -/
theorem length_lt_or_eq_pred_of_ne_ones
    {r : ℕ} {c : Composition r}
    (hc : c ≠ Composition.ones r) :
    c.length < r - 1 ∨ c.length = r - 1 := by
  have hlength_le : c.length ≤ r := c.length_le
  have hlength_ne : c.length ≠ r := by
    intro hlength
    apply hc
    exact Composition.eq_ones_iff_length.mpr hlength
  have hlength_lt : c.length < r := lt_of_le_of_ne hlength_le hlength_ne
  have hpred : c.length ≤ r - 1 := Nat.le_pred_of_lt hlength_lt
  exact lt_or_eq_of_le hpred

/-- Separate near-zero norm bounds for lower and critical block counts give a bound
for the sum over non-all-ones compositions of `r`, uniform on any parameter set `K`.
The sum of majorants uses `lowerBound` below `r - 1` blocks and `criticalBound`
at `r - 1` blocks. -/
theorem norm_sum_nonOnes_le_of_length_split
    {r : ℕ} {Θ : Type u} {E : Type v}
    [NormedAddCommGroup E] (K : Set Θ)
    (b : Composition r → Θ → ℝ → E)
    (lowerBound criticalBound : Composition r → Θ → ℝ → ℝ)
    (h_lower : ∀ c, c ≠ Composition.ones r → c.length < r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ lowerBound c u t)
    (h_critical : ∀ c, c ≠ Composition.ones r → c.length = r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ criticalBound c u t) :
    ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < δ →
      ‖∑ c : Composition r,
          if c = Composition.ones r then 0 else b c u t‖ ≤
        (∑ c : Composition r,
          if c = Composition.ones r then 0
          else if c.length < r - 1 then lowerBound c u t else criticalBound c u t) := by
  let branchBound : Composition r → Θ → ℝ → ℝ := fun c u t ↦
    if c.length < r - 1 then lowerBound c u t else criticalBound c u t
  have hbranch : ∀ c, c ≠ Composition.ones r →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ branchBound c u t := by
    intro c hc
    rcases length_lt_or_eq_pred_of_ne_ones hc with hlow | hcritical
    · simpa only [branchBound, ite_eq_left hlow] using h_lower c hc hlow
    · have hnotlow : ¬ c.length < r - 1 := Nat.not_lt_of_ge hcritical.ge
      simpa only [branchBound, ite_eq_right hnotlow] using
        h_critical c hc hcritical
  have hbranch_eventually (c : Composition r) (hc : c ≠ Composition.ones r) :
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ K, ‖b c u t‖ ≤ branchBound c u t := by
    obtain ⟨δ, hδ, hδ_spec⟩ := hbranch c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, ?_⟩
    intro t ht u hu
    have hnorm : ‖t‖ < δ := by
      simpa only [dist_zero_right] using ht
    exact hδ_spec u hu t hnorm
  have hbranch_eventually' (c : Composition r) :
      ∀ᶠ t in 𝓝 (0 : ℝ), c ≠ Composition.ones r →
        ∀ u ∈ K, ‖b c u t‖ ≤ branchBound c u t := by
    by_cases hc : c = Composition.ones r
    · filter_upwards [] with t hct
      exact (hct hc).elim
    · simpa [hc] using hbranch_eventually c hc
  have hAll : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ c : Composition r,
      c ≠ Composition.ones r → ∀ u ∈ K,
        ‖b c u t‖ ≤ branchBound c u t :=
    (Filter.eventually_all).mpr hbranch_eventually'
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hAll
  refine ⟨δ, hδ, ?_⟩
  intro u hu t ht
  have hbranches : ∀ c : Composition r, c ≠ Composition.ones r →
      ‖b c u t‖ ≤ branchBound c u t := by
    intro c hc
    have hdist : dist t 0 < δ := by
      simpa only [dist_zero_right] using ht
    exact hδ_spec hdist c hc u hu
  have hsum := LocalCutoff.GraphTransform.UniformRemainder.finiteNonDistinguishedSum_norm_le
    (Composition.ones r) (fun c : Composition r ↦ b c u t)
      (fun c : Composition r ↦ branchBound c u t) hbranches
  simpa only [branchBound] using hsum

/-- If the sum of the lower and critical branch majorants is bounded by `η * ‖t‖`
for every parameter in `K` and every increment `t`, the norm of the non-all-ones
composition sum satisfies the same bound on a common positive radius. -/
theorem norm_sum_nonOnes_le_of_length_split_budget
    {r : ℕ} {Θ : Type u} {E : Type v}
    [NormedAddCommGroup E] (K : Set Θ)
    (b : Composition r → Θ → ℝ → E)
    (lowerBound criticalBound : Composition r → Θ → ℝ → ℝ)
    (η : ℝ)
    (h_lower : ∀ c, c ≠ Composition.ones r → c.length < r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ lowerBound c u t)
    (h_critical : ∀ c, c ≠ Composition.ones r → c.length = r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ criticalBound c u t)
    (hbudget : ∀ u ∈ K, ∀ t : ℝ,
      (∑ c : Composition r,
        if c = Composition.ones r then 0
        else if c.length < r - 1 then lowerBound c u t else criticalBound c u t) ≤
        η * ‖t‖) :
    ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < δ →
      ‖∑ c : Composition r,
          if c = Composition.ones r then 0 else b c u t‖ ≤ η * ‖t‖ := by
  obtain ⟨δ, hδ, hsum⟩ := norm_sum_nonOnes_le_of_length_split
    K b lowerBound criticalBound h_lower h_critical
  refine ⟨δ, hδ, ?_⟩
  intro u hu t ht
  exact (hsum u hu t ht).trans (hbudget u hu t)

/-- Linear near-zero bounds for lower and critical block counts give a common positive
radius, uniform on `K`, on which the norm of the non-all-ones composition sum is
bounded by the sum of the selected branch coefficients times `‖t‖`. -/
theorem norm_sum_nonOnes_le_mul_of_length_split
    {r : ℕ} {Θ : Type u} {E : Type v}
    [NormedAddCommGroup E] (K : Set Θ)
    (b : Composition r → Θ → ℝ → E)
    (lowerBound criticalBound : Composition r → ℝ)
    (h_lower : ∀ c, c ≠ Composition.ones r → c.length < r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ lowerBound c * ‖t‖)
    (h_critical : ∀ c, c ≠ Composition.ones r → c.length = r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ criticalBound c * ‖t‖) :
    ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < δ →
      ‖∑ c : Composition r,
          if c = Composition.ones r then 0 else b c u t‖ ≤
        (∑ c : Composition r,
          if c = Composition.ones r then 0
          else if c.length < r - 1 then lowerBound c else criticalBound c) *
          ‖t‖ := by
  let coefficient : Composition r → ℝ := fun c ↦
    if c.length < r - 1 then lowerBound c else criticalBound c
  have hbranch : ∀ c, c ≠ Composition.ones r →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < δ → ‖b c u t‖ ≤ coefficient c * ‖t‖ := by
    intro c hc
    rcases length_lt_or_eq_pred_of_ne_ones hc with hlow | hcritical
    · simpa only [coefficient, ite_eq_left hlow] using h_lower c hc hlow
    · have hnotlow : ¬ c.length < r - 1 := Nat.not_lt_of_ge hcritical.ge
      simpa only [coefficient, ite_eq_right hnotlow] using h_critical c hc hcritical
  exact LocalCutoff.GraphTransform.UniformRemainder.finiteNonDistinguishedSum_uniformBoundOn
    (Composition.ones r) K b coefficient hbranch

/-- If the sum of the selected lower and critical branch coefficients is at most `η`,
the branchwise linear bounds give a common positive radius on which the norm of the
non-all-ones composition sum is at most `η * ‖t‖`, uniformly on `K`. -/
theorem norm_sum_nonOnes_le_mul_of_length_split_budget
    {r : ℕ} {Θ : Type u} {E : Type v}
    [NormedAddCommGroup E] (K : Set Θ)
    (b : Composition r → Θ → ℝ → E)
    (lowerBound criticalBound : Composition r → ℝ)
    (η : ℝ)
    (h_lower : ∀ c, c ≠ Composition.ones r → c.length < r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ lowerBound c * ‖t‖)
    (h_critical : ∀ c, c ≠ Composition.ones r → c.length = r - 1 →
      ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ,
        ‖t‖ < δ → ‖b c u t‖ ≤ criticalBound c * ‖t‖)
    (hbudget :
      (∑ c : Composition r,
        if c = Composition.ones r then 0
        else if c.length < r - 1 then lowerBound c else criticalBound c) ≤ η) :
    ∃ δ > 0, ∀ u ∈ K, ∀ t : ℝ, ‖t‖ < δ →
      ‖∑ c : Composition r,
          if c = Composition.ones r then 0 else b c u t‖ ≤ η * ‖t‖ := by
  obtain ⟨δ, hδ, hsum⟩ :=
    norm_sum_nonOnes_le_mul_of_length_split
      K b lowerBound criticalBound h_lower h_critical
  refine ⟨δ, hδ, ?_⟩
  intro u hu t ht
  have hcoeff := mul_le_mul_of_nonneg_right hbudget (norm_nonneg t)
  calc
    ‖∑ c : Composition r,
        if c = Composition.ones r then 0 else b c u t‖ ≤
        (∑ c : Composition r,
          if c = Composition.ones r then 0
          else if c.length < r - 1 then lowerBound c else criticalBound c) *
          ‖t‖ := hsum u hu t ht
    _ ≤ η * ‖t‖ := hcoeff

end Composition
