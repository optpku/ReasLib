/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# One-step estimates for Q-convergence

An eventual linear estimate bounds the next norm error by a fixed fraction
of the current error. A superlinear estimate uses positive factors tending
to zero, and a quadratic estimate bounds the next error by a constant
times the squared current error. For a convergent sequence the quadratic
estimate implies the superlinear estimate, which in turn implies the
linear estimate.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

universe u

namespace QConvergence

/-- The next norm error relative to `fStar` is eventually at most the current
norm error multiplied by a fixed constant strictly between zero and one. -/
def HasLinearEstimate {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) : Prop :=
  ∃ c : ℝ,
    0 < c ∧
      c < 1 ∧
        ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ c * ‖f v - fStar‖

/-- A linear estimate holds exactly when, from some index onward, each next norm
error is at most the current norm error times a fixed factor strictly between zero and one. -/
theorem hasLinearEstimate_iff {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) :
    HasLinearEstimate f fStar ↔
      ∃ c : ℝ,
        0 < c ∧
          c < 1 ∧
            ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ c * ‖f v - fStar‖ :=
  Iff.rfl

/-- The next norm error relative to `fStar` is eventually at most the current
norm error multiplied by an everywhere positive coefficient sequence tending to zero. -/
def HasSuperlinearEstimate {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) : Prop :=
  ∃ c : ℕ → ℝ,
    (∀ v : ℕ, 0 < c v) ∧
      Filter.Tendsto c Filter.atTop (nhds 0) ∧
        ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ c v * ‖f v - fStar‖

/-- A superlinear estimate holds exactly when an everywhere positive sequence tending
to zero gives one-step norm error bounds from some index onward. -/
theorem hasSuperlinearEstimate_iff {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) :
    HasSuperlinearEstimate f fStar ↔
      ∃ c : ℕ → ℝ,
        (∀ v : ℕ, 0 < c v) ∧
          Filter.Tendsto c Filter.atTop (nhds 0) ∧
            ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ c v * ‖f v - fStar‖ :=
  Iff.rfl

/-- The next norm error relative to `fStar` is eventually at most a positive
constant times the square of the current norm error. -/
def HasQuadraticEstimate {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) : Prop :=
  ∃ C : ℝ,
    0 < C ∧
      ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ C * ‖f v - fStar‖ ^ 2

/-- A quadratic estimate holds exactly when a positive constant times the squared
current norm error bounds the next norm error from some index onward. -/
theorem hasQuadraticEstimate_iff {H : Type u} [NormedAddCommGroup H]
    (f : ℕ → H) (fStar : H) :
    HasQuadraticEstimate f fStar ↔
      ∃ C : ℝ,
        0 < C ∧
          ∃ v0 : ℕ, ∀ v ≥ v0, ‖f (v + 1) - fStar‖ ≤ C * ‖f v - fStar‖ ^ 2 :=
  Iff.rfl

variable {H : Type u} [NormedAddCommGroup H] (f : ℕ → H) (fStar : H)

/-- If `f` converges to `fStar` and `C > 0`, a strictly positive coefficient sequence
tending to zero bounds `C` times the squared norm error by the coefficient times
the norm error at every index. -/
lemma quadratic_le_vanishingLinearControl
    (hconv : Filter.Tendsto f Filter.atTop (nhds fStar))
    {C : ℝ} (hC : 0 < C) :
    ∃ c : ℕ → ℝ,
      (∀ v : ℕ, 0 < c v) ∧
        Filter.Tendsto c Filter.atTop (nhds 0) ∧
          ∀ v : ℕ, C * ‖f v - fStar‖ ^ 2 ≤ c v * ‖f v - fStar‖ := by
  -- Convert convergence of the iterates into convergence of the error norms.
  have hnorm : Filter.Tendsto (fun v => ‖f v - fStar‖) Filter.atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hconv
  -- Use a positive perturbation so the control coefficient stays strictly positive.
  refine ⟨fun v => C * ‖f v - fStar‖ + 1 / ((v : ℝ) + 1), ?_, ?_, ?_⟩
  · intro v
    have hrecip : 0 < 1 / ((v : ℝ) + 1) := by
      positivity
    have hmul : 0 ≤ C * ‖f v - fStar‖ := by
      exact mul_nonneg hC.le (norm_nonneg _)
    linarith
  · have hmul :
        Filter.Tendsto (fun v => C * ‖f v - fStar‖) Filter.atTop (nhds (C * 0)) := by
      simpa using hnorm.const_mul C
    have hrecip :
        Filter.Tendsto (fun v : ℕ => 1 / ((v : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hmul.add hrecip
  · intro v
    have hnorm_nonneg : 0 ≤ ‖f v - fStar‖ := norm_nonneg _
    have hrecip_nonneg : 0 ≤ 1 / ((v : ℝ) + 1) := by
      positivity
    simp only [pow_two]
    nlinarith [mul_nonneg hrecip_nonneg hnorm_nonneg]

/-- For a sequence `f` converging to `fStar`, an eventual quadratic bound on
the next norm error gives a superlinear estimate with everywhere positive
coefficients tending to zero. -/
theorem hasSuperlinearEstimate_of_quadratic
    (hconv : Filter.Tendsto f Filter.atTop (nhds fStar))
    (hquad : HasQuadraticEstimate f fStar) :
    HasSuperlinearEstimate f fStar := by
  rw [hasQuadraticEstimate_iff] at hquad
  rw [hasSuperlinearEstimate_iff]
  rcases hquad with ⟨C, hC, v0, hv0⟩
  -- Package the quadratic coefficient into a positive control that tends to zero.
  rcases quadratic_le_vanishingLinearControl f fStar hconv hC with
    ⟨c, hc_pos, hc_tendsto, hc_dom⟩
  refine ⟨c, hc_pos, hc_tendsto, v0, ?_⟩
  -- Reuse the original threshold and bound the quadratic term by the new control.
  intro v hv
  exact (hv0 v hv).trans (hc_dom v)

/-- A superlinear estimate for the norm errors of `f` relative to `fStar`
gives an eventual one-step norm-error bound with a fixed factor strictly
between zero and one. -/
theorem hasLinearEstimate_of_superlinear
    (hsuper : HasSuperlinearEstimate f fStar) :
    HasLinearEstimate f fStar := by
  rw [hasSuperlinearEstimate_iff] at hsuper
  rw [hasLinearEstimate_iff]
  rcases hsuper with ⟨c, hc_pos, hc_tendsto, v0, hv0⟩
  have hhalf_pos : 0 < (1 : ℝ) / 2 := by
    norm_num
  -- Extract an index beyond which the vanishing control is below `1 / 2`.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hc_tendsto.eventually (Iio_mem_nhds hhalf_pos))
  refine ⟨(1 : ℝ) / 2, ?_, ?_, max v0 N, ?_⟩
  · norm_num
  · norm_num
  · intro v hv
    have hv0' : ‖f (v + 1) - fStar‖ ≤ c v * ‖f v - fStar‖ := by
      exact hv0 v (le_trans (le_max_left _ _) hv)
    have hc_small : c v < (1 : ℝ) / 2 := by
      exact hN v (le_trans (le_max_right _ _) hv)
    have hnorm_nonneg : 0 ≤ ‖f v - fStar‖ := norm_nonneg _
    -- Freeze the variable coefficient by the fixed contraction factor `1 / 2`.
    calc
      ‖f (v + 1) - fStar‖ ≤ c v * ‖f v - fStar‖ := hv0'
      _ ≤ ((1 : ℝ) / 2) * ‖f v - fStar‖ := by
        exact mul_le_mul_of_nonneg_right (le_of_lt hc_small) hnorm_nonneg

end QConvergence
