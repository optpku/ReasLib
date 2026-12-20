/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Isolated zeros of real functions

If a real function is differentiable at a zero and its derivative there is
nonzero, the zero is isolated. The theorem gives a positive radius on which
every point other than the center has nonzero function value.
-/

@[expose] public section

namespace Real

/-- A zero of a real function with a nonzero derivative is isolated in a positive punctured radius. -/
theorem isolated_zero_of_differentiableAt_deriv_ne_zero
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_zero : f x₀ = 0)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → f y ≠ 0 := by
  have h_ne_zero : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ 0 := by
    simpa [hf_zero, nhdsWithin, Set.compl_singleton_eq] using
      (hf_diff.hasDerivAt.eventually_ne (c := f x₀) hf_deriv_ne_zero)
  rcases (Metric.mem_nhdsWithin_iff.mp h_ne_zero) with ⟨c, hc_pos, hc_subset⟩
  refine ⟨c, hc_pos, ?_⟩
  intro y hy
  rcases hy with ⟨hy_pos, hy_lt⟩
  have hy_ball : y ∈ Metric.ball x₀ c := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_sub_comm] using hy_lt
  have hy_ne : y ≠ x₀ := by
    exact sub_ne_zero.mp (abs_pos.mp hy_pos)
  have hy_punctured : y ∈ ({x₀} : Set ℝ)ᶜ := by
    simp [hy_ne]
  exact hc_subset ⟨hy_ball, hy_punctured⟩

end Real
