/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/


module

public import ReasLib.Probability.Percolation.Threshold
public import ReasLib.Analysis.Real.UnitInterval
public import Mathlib.Tactic.Linarith

/-!
# Bounds on critical percolation probabilities

This module turns subcritical vanishing and supercritical positivity into
bounds on the critical parameter. If percolation vanishes below
`1 / (2 * d - 1)`, is positive in dimension two above `2 / 3`, and the
critical parameter is antitone in dimension, the critical parameter in each
dimension `d ≥ 2` lies between these bounds. A separate criterion gives
critical parameter one in dimension one.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

@[expose] public section

open scoped unitInterval
open unitInterval

/-- For every natural dimension `d ≥ 2`, the real number `1 / (2 * d - 1)` belongs to the closed unit interval. -/
theorem lowerThreshold_mem_unitInterval {d : ℕ} (hd : 2 ≤ d) :
    ((1 : ℝ) / (2 * d - 1)) ∈ I := by
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have h_den_nonneg : 0 ≤ 2 * (d : ℝ) - 1 := by
    nlinarith
  have h_den_ge_one : (1 : ℝ) ≤ 2 * (d : ℝ) - 1 := by
    nlinarith
  constructor
  · exact one_div_nonneg.mpr h_den_nonneg
  · have h_inv : 1 / (2 * (d : ℝ) - 1) ≤ 1 / (1 : ℝ) :=
      one_div_le_one_div_of_le zero_lt_one h_den_ge_one
    simpa using h_inv

/-- The comparison point `1 / (2 * d - 1)` in the closed real unit interval for a dimension `d ≥ 2`. -/
noncomputable def lowerThresholdUnitInterval (d : ℕ) (hd : 2 ≤ d) : unitInterval :=
  ⟨(1 : ℝ) / (2 * d - 1), lowerThreshold_mem_unitInterval hd⟩

/-- If `θ 2` is positive at every parameter strictly above `2 / 3`, its critical value is at most `2 / 3`. -/
theorem criticalPercolationValue_two_le_twoThirds
    (θ : ℕ → unitInterval → NNReal)
    (h_two_dim_supercritical :
      ∀ p : unitInterval, (2 : ℝ) / 3 < (p : ℝ) → 0 < θ 2 p) :
    criticalPercolationValue (θ 2) ≤ twoThirdsUnitInterval := by
  by_contra h_not_le
  have h_lt : twoThirdsUnitInterval < criticalPercolationValue (θ 2) := lt_of_not_ge h_not_le
  obtain ⟨q, hq_lower, hq_upper⟩ :=
    exists_between h_lt
  -- The intermediate point is supercritical, so the infimum cannot stay above it.
  have hq_pos : 0 < θ 2 q := h_two_dim_supercritical q <| by
    simpa [twoThirdsUnitInterval] using (Subtype.coe_lt_coe.mpr hq_lower)
  have h_crit_le_q : criticalPercolationValue (θ 2) ≤ q :=
    criticalPercolationValue_le_of_positive (θ 2) hq_pos
  exact hq_upper.not_ge h_crit_le_q

/-- If `θ 1` vanishes below `1` and is positive at `1`, its critical value equals `1`. -/
theorem criticalPercolationProbability_eq_one
    (θ : ℕ → unitInterval → NNReal)
    (h_dim_one_subcritical :
      ∀ p : unitInterval, (p : ℝ) < 1 → θ 1 p = 0)
    (h_dim_one_open : 0 < θ 1 (1 : unitInterval)) :
    criticalPercolationValue (θ 1) = 1 := by
  -- Every point strictly below `1` is subcritical, so the threshold is at least `1`.
  have h_one_le : (1 : unitInterval) ≤ criticalPercolationValue (θ 1) :=
    subcriticalPoint_le_criticalPercolationValue (θ 1) 1 fun p hp ↦
      h_dim_one_subcritical p (by simpa using hp)
  -- Positivity at `p = 1` gives the matching upper bound from the defining infimum.
  have h_crit_le_one : criticalPercolationValue (θ 1) ≤ (1 : unitInterval) :=
    criticalPercolationValue_le_of_positive (θ 1) h_dim_one_open
  exact le_antisymm h_crit_le_one h_one_le

/-- Suppose `θ d` vanishes below `1 / (2 * d - 1)` for `d ≥ 2`, `θ 2` is positive above
`2 / 3`, and the critical values are antitone in dimension. Then in each dimension `d ≥ 2`,
the real critical value lies in `[1 / (2 * d - 1), 2 / 3]`. -/
theorem criticalPercolationProbability_mem_Icc
    (θ : ℕ → unitInterval → NNReal)
    (h_subcritical :
      ∀ ⦃d : ℕ⦄, 2 ≤ d →
        ∀ p : unitInterval, (p : ℝ) < (1 : ℝ) / (2 * d - 1) → θ d p = 0)
    (h_two_dim_supercritical :
      ∀ p : unitInterval, (2 : ℝ) / 3 < (p : ℝ) → 0 < θ 2 p)
    (h_antitone : Antitone (fun d ↦ criticalPercolationValue (θ d)))
    {d : ℕ} (hd : 2 ≤ d) :
    (criticalPercolationValue (θ d) : ℝ) ∈
      Set.Icc ((1 : ℝ) / (2 * d - 1)) ((2 : ℝ) / 3) := by
  -- The subcritical estimate gives the lower endpoint of the interval.
  have h_lower_unit :
      lowerThresholdUnitInterval d hd ≤ criticalPercolationValue (θ d) :=
    subcriticalPoint_le_criticalPercolationValue (θ d) (lowerThresholdUnitInterval d hd) fun p hp ↦
      h_subcritical hd p (by simpa [lowerThresholdUnitInterval] using (Subtype.coe_lt_coe.mpr hp))
  -- Antitonicity reduces the upper endpoint to the two-dimensional estimate.
  have h_two_dim_upper : criticalPercolationValue (θ 2) ≤ twoThirdsUnitInterval :=
    criticalPercolationValue_two_le_twoThirds θ h_two_dim_supercritical
  have h_upper_unit : criticalPercolationValue (θ d) ≤ twoThirdsUnitInterval :=
    le_trans (h_antitone hd) h_two_dim_upper
  -- Convert the `unitInterval` bounds into the claimed real interval membership.
  refine ⟨?_, ?_⟩
  · simpa [lowerThresholdUnitInterval] using (Subtype.coe_le_coe.mpr h_lower_unit)
  · simpa [twoThirdsUnitInterval] using (Subtype.coe_le_coe.mpr h_upper_unit)

/-- Suppose `θ 1` vanishes below `1` and is positive at `1`, `θ d` vanishes below
`1 / (2 * d - 1)` for `d ≥ 2`, `θ 2` is positive above `2 / 3`, and critical values are
antitone in dimension. The critical value equals `1` in dimension `1`, and its real value lies
in `[1 / (2 * d - 1), 2 / 3]` in every dimension `d ≥ 2`. -/
theorem criticalPercolationProbability_eq_one_and_mem_Icc
    (θ : ℕ → unitInterval → NNReal)
    (h_dim_one_subcritical :
      ∀ p : unitInterval, (p : ℝ) < 1 → θ 1 p = 0)
    (h_dim_one_open : 0 < θ 1 (1 : unitInterval))
    (h_subcritical :
      ∀ ⦃d : ℕ⦄, 2 ≤ d →
        ∀ p : unitInterval, (p : ℝ) < (1 : ℝ) / (2 * d - 1) → θ d p = 0)
    (h_two_dim_supercritical :
      ∀ p : unitInterval, (2 : ℝ) / 3 < (p : ℝ) → 0 < θ 2 p)
    (h_antitone : Antitone (fun d ↦ criticalPercolationValue (θ d)))
    :
    criticalPercolationValue (θ 1) = 1 ∧
      ∀ ⦃d : ℕ⦄, 2 ≤ d →
        (criticalPercolationValue (θ d) : ℝ) ∈
          Set.Icc ((1 : ℝ) / (2 * d - 1)) ((2 : ℝ) / 3) := by
  constructor
  · exact criticalPercolationProbability_eq_one θ h_dim_one_subcritical h_dim_one_open
  · intro d hd
    exact criticalPercolationProbability_mem_Icc θ h_subcritical h_two_dim_supercritical
      h_antitone hd

end
