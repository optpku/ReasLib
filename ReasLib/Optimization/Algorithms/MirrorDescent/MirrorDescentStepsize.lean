/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Real.Sqrt

@[expose] public section

noncomputable section

universe u

section

/-- The predefined diminishing mirror-descent stepsize family
`t_k = √(2σ) / (L_f √(k + 1))`. -/
def mirror_descent_predefined_diminishing_stepsize (Lf σ : ℝ) : ℕ → ℝ :=
  fun k ↦ Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))

/-- Evaluating the predefined diminishing stepsize family at iteration `k` gives
`√(2σ) / (L_f √(k + 1))`. -/
@[simp] theorem mirror_descent_predefined_diminishing_stepsize_apply (Lf σ : ℝ) (k : ℕ) :
    mirror_descent_predefined_diminishing_stepsize Lf σ k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := rfl

end

section

variable {E : Type u} [NormedAddCommGroup E]

/-- The adaptive mirror-descent stepsize family uses the fallback bound `L_f` when
`‖g k‖ = 0` and otherwise uses the realized norm `‖g k‖`. -/
def mirror_descent_adaptive_stepsize (Lf σ : ℝ) (g : ℕ → E) : ℕ → ℝ :=
  fun k ↦
    if _ : ‖g k‖ = 0 then
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1))
    else
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1))

/-- If the chosen subgradient vanishes at iteration `k`, the adaptive stepsize rule agrees with the
fallback formula `√(2σ) / (L_f √(k + 1))`. -/
@[simp] theorem mirror_descent_adaptive_stepsize_apply_zero
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k = 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)) := by
  simp [mirror_descent_adaptive_stepsize, hg]

/-- If the chosen subgradient is nonzero at iteration `k`, the adaptive stepsize rule is
`√(2σ) / (‖g_k‖ √(k + 1))`. -/
@[simp] theorem mirror_descent_adaptive_stepsize_apply_nonzero
    (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k ≠ 0) :
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1)) := by
  have hnorm : ‖g k‖ ≠ 0 := by
    intro hzero
    exact hg (by simpa [norm_eq_zero] using hzero)
  simp [mirror_descent_adaptive_stepsize, hnorm]

end

end
