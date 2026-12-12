/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai, Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real affine perturbation bounds

A single positive step size can preserve the positivity of finitely many affine
expressions whose values at zero are positive. For a scalar expression
`P + D * δ` with nonzero `P` and `D`, solving for a small nonzero target
gives a perturbation whose magnitude lies between one half and three halves of
`|P / D|`. A sufficiently small nonzero perturbation with `|D * δ| ≤ |P| / 2`
keeps the perturbed magnitude between one half and three halves of `|P|`.
-/

public section

open Filter

namespace Real

/-- A finite collection of positive margins remains positive under sufficiently
small common additive perturbations, regardless of the perturbation signs. -/
theorem exists_pos_forall_add_mul_pos {ι : Type*} [Finite ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < a i + ε * b i := by
  have hevent : ∀ᶠ ε in nhds (0 : ℝ), ∀ i, 0 < a i + ε * b i := by
    apply Filter.eventually_all.mpr
    intro i
    have hcont : ContinuousAt (fun ε : ℝ ↦ a i + ε * b i) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    exact continuousAt_const.eventually_lt hcont (by simpa using ha i)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨δ / 2, by positivity, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- A nonzero affine expression can be made arbitrarily small by choosing a nonzero
target value and solving for the perturbation. -/
theorem exists_affine_eq_near_zero (P D ε : ℝ) (hP : P ≠ 0) (hD : D ≠ 0)
    (hε : 0 < ε) :
    ∃ τ δ : ℝ, 0 < |τ| ∧ |τ| < min ε (|P| / 2) ∧
      δ = (τ - P) / D ∧ P + D * δ = τ := by
  -- Halving the smaller of the two positive bounds gives the target radius.
  have hPabs : 0 < |P| := abs_pos.mpr hP
  have hHalfP : 0 < |P| / 2 := by linarith
  have hMin : 0 < min ε (|P| / 2) := lt_min hε hHalfP
  refine ⟨min ε (|P| / 2) / 2, (min ε (|P| / 2) / 2 - P) / D, ?_, ?_, rfl, ?_⟩
  · rw [abs_of_pos]
    · exact half_pos hMin
    · exact half_pos hMin
  · rw [abs_of_pos (half_pos hMin)]
    linarith
  -- The chosen quotient solves the affine equation because its denominator is nonzero.
  · field_simp [hD]
    ring

/-- Solving for a near-cancelling perturbation places its magnitude between one half
and three halves of the cancellation scale. -/
theorem abs_sub_div_mem_Icc_of_abs_le_half (P D τ : ℝ) (hP : P ≠ 0) (hD : D ≠ 0)
    (hτ : |τ| ≤ |P| / 2) :
    |(τ - P) / D| ∈
      Set.Icc ((1 / 2 : ℝ) * |P / D|) ((3 / 2 : ℝ) * |P / D|) := by
  -- Triangle inequalities first bound the numerator independently of the denominator.
  have hNumeratorLower : |P| / 2 ≤ |τ - P| := by
    have hTriangle : |P| ≤ |τ - P| + |τ| := by
      calc
        |P| = |(P - τ) + τ| := by
          congr 1
          ring
        _ ≤ |P - τ| + |τ| := abs_add_le (P - τ) τ
        _ = |τ - P| + |τ| := by rw [abs_sub_comm]
    linarith
  have hNumeratorUpper : |τ - P| ≤ (3 / 2 : ℝ) * |P| := by
    have hTriangle : |τ - P| ≤ |τ| + |P| := abs_sub τ P
    linarith
  have hDabs : 0 < |D| := abs_pos.mpr hD
  -- Dividing both numerator estimates by the common positive denominator preserves order.
  rw [abs_div, abs_div]
  constructor
  · calc
      (1 / 2 : ℝ) * (|P| / |D|) = (|P| / 2) / |D| := by ring
      _ ≤ |τ - P| / |D| := (div_le_div_iff_of_pos_right hDabs).2 hNumeratorLower
  · calc
      |τ - P| / |D| ≤ ((3 / 2 : ℝ) * |P|) / |D| :=
        (div_le_div_iff_of_pos_right hDabs).2 hNumeratorUpper
      _ = (3 / 2 : ℝ) * (|P| / |D|) := by ring

/-- A nonzero affine leading term admits an arbitrarily small nonzero perturbation
whose correction cannot cancel more than half of it. -/
theorem exists_abs_mul_le_half (P D ε : ℝ) (hP : P ≠ 0) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < |δ| ∧ |δ| < ε ∧ |D * δ| ≤ |P| / 2 := by
  -- A zero correction coefficient permits any sufficiently small positive perturbation.
  by_cases hD : D = 0
  · refine ⟨ε / 2, ?_, ?_, ?_⟩
    · rw [abs_of_pos (half_pos hε)]
      exact half_pos hε
    · rw [abs_of_pos (half_pos hε)]
      linarith
    · simp only [hD, zero_mul, abs_zero]
      positivity
  -- Otherwise cap the perturbation by the quotient that spends half the leading term.
  · have hPabs : 0 < |P| := abs_pos.mpr hP
    have hDabs : 0 < |D| := abs_pos.mpr hD
    have hTwoPos : (0 : ℝ) < 2 := by norm_num
    have hChoice : 0 < min (ε / 2) (|P| / (2 * |D|)) :=
      lt_min (half_pos hε) (div_pos hPabs (mul_pos hTwoPos hDabs))
    refine ⟨min (ε / 2) (|P| / (2 * |D|)), ?_, ?_, ?_⟩
    · rw [abs_of_pos hChoice]
      exact hChoice
    · rw [abs_of_pos hChoice]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · rw [abs_mul, abs_of_pos hChoice]
      calc
        |D| * min (ε / 2) (|P| / (2 * |D|)) ≤
            |D| * (|P| / (2 * |D|)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg D)
        _ = |P| / 2 := by field_simp [abs_ne_zero.mpr hD]

/-- A correction bounded by half of the leading term retains between one half and
three halves of its magnitude. -/
theorem abs_affine_mem_Icc_of_abs_mul_le_half (P D δ : ℝ) (hP : P ≠ 0)
    (hδ : |D * δ| ≤ |P| / 2) :
    |P + D * δ| ∈ Set.Icc (|P| / 2) ((3 / 2 : ℝ) * |P|) := by
  constructor
  · -- Reconstructing `P` from the perturbed term gives the lower estimate.
    have hTriangle : |P| ≤ |P + D * δ| + |D * δ| := by
      calc
        |P| = |(P + D * δ) + (-(D * δ))| := by
          congr 1
          ring
        _ ≤ |P + D * δ| + |-(D * δ)| := abs_add_le _ _
        _ = |P + D * δ| + |D * δ| := by rw [abs_neg]
    linarith
  · -- The direct triangle inequality and the correction budget give the upper estimate.
    have hTriangle : |P + D * δ| ≤ |P| + |D * δ| := abs_add_le _ _
    linarith

end Real
