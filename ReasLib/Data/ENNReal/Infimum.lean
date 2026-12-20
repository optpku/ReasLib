/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-!
# Zero infima in the extended nonnegative reals

A family in `ℝ≥0∞` has infimum zero exactly when some value is strictly
below every given positive real tolerance. A single extended nonnegative
real is zero if it is bounded above by all reciprocals `1 / (k + 1)`.

The first criterion converts cutoff infima into tolerance estimates for
uniform integrability. The reciprocal bound is used to show that a
measure approximation has zero excess.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020),
  Chapters 1 and 6, for the measure approximation and uniform integrability
  applications, respectively.
-/

public section

open scoped ENNReal

/-- The infimum of a range in `ℝ≥0∞` vanishes exactly when the range contains
a value below each positive real tolerance. -/
lemma sInfRange_eq_zero_iff_forall_epsilon {κ : Type*} (Φ : κ → ℝ≥0∞) :
    sInf (Set.range Φ) = 0 ↔ ∀ ε : ℝ, 0 < ε → ∃ k, Φ k < ENNReal.ofReal ε := by
  change sInf (Set.range Φ) = ⊥ ↔ ∀ ε : ℝ, 0 < ε → ∃ k, Φ k < ENNReal.ofReal ε
  rw [sInf_eq_bot]
  constructor
  · intro h ε hε
    obtain ⟨a, ha, ha_lt⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    rcases ha with ⟨k, rfl⟩
    exact ⟨k, ha_lt⟩
  · intro h η hη
    by_cases hη_top : η = ⊤
    · obtain ⟨k, hk⟩ := h 1 zero_lt_one
      refine ⟨Φ k, ⟨k, rfl⟩, ?_⟩
      simpa [hη_top] using (lt_of_lt_of_le hk le_top)
    · have hη_real : 0 < η.toReal := ENNReal.toReal_pos (ne_of_gt hη) hη_top
      obtain ⟨k, hk⟩ := h η.toReal hη_real
      refine ⟨Φ k, ⟨k, rfl⟩, ?_⟩
      simpa [ENNReal.ofReal_toReal hη_top] using hk

namespace ENNReal

/-- An `ℝ≥0∞` value bounded by every reciprocal `1 / (k + 1)` must be
zero. -/
lemma eq_zero_of_le_ofReal_inv_natSucc {x : ℝ≥0∞}
    (hx : ∀ k : ℕ, x ≤ ENNReal.ofReal (1 / (k + 1 : ℝ))) :
    x = 0 := by
  by_contra hx0
  have hx_le_one : x ≤ 1 := by
    simpa using hx 0
  have hx_ne_top : x ≠ ∞ := ne_top_of_le_ne_top (by simp) hx_le_one
  have hx_toReal_pos : 0 < x.toReal := ENNReal.toReal_pos hx0 hx_ne_top
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx_toReal_pos
  have hxk := hx k
  have hnonneg : 0 ≤ 1 / (k + 1 : ℝ) := by
    positivity
  rw [ENNReal.le_ofReal_iff_toReal_le hx_ne_top hnonneg] at hxk
  exact not_lt_of_ge hxk hk

end ENNReal
