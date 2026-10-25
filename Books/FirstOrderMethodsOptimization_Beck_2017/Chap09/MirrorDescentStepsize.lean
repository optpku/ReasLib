module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ReasLib.Optimization.Algorithms.MirrorDescent.MirrorDescentStepsize

@[expose] public section

universe u

/- mirror_descent_predefined_diminishing_stepsize
The predefined diminishing mirror-descent stepsize family
`t_k = √(2σ) / (L_f √(k + 1))`. -/
#check (_root_.mirror_descent_predefined_diminishing_stepsize : ℝ → ℝ → ℕ → ℝ)

/- mirror_descent_predefined_diminishing_stepsize_apply
Evaluating the predefined diminishing stepsize family at iteration `k` gives the textbook
closed form `√(2σ) / (L_f √(k + 1))`. -/
#check (_root_.mirror_descent_predefined_diminishing_stepsize_apply :
  ∀ (Lf σ : ℝ) (k : ℕ),
    mirror_descent_predefined_diminishing_stepsize Lf σ k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)))

/- mirror_descent_adaptive_stepsize
The adaptive mirror-descent stepsize family from Theorem 9.18: it uses the fallback bound
`L_f` when the chosen subgradient vanishes and otherwise uses the realized norm `‖g_k‖`. -/
#check (_root_.mirror_descent_adaptive_stepsize :
  {E : Type u} → [NormedAddCommGroup E] → ℝ → ℝ → (ℕ → E) → ℕ → ℝ)

/- mirror_descent_adaptive_stepsize_apply_zero
If the chosen subgradient vanishes at iteration `k`, the adaptive stepsize rule agrees with the
fallback formula `√(2σ) / (L_f √(k + 1))`. -/
#check (_root_.mirror_descent_adaptive_stepsize_apply_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k = 0),
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (Lf * Real.sqrt ((k : ℝ) + 1)))

/- mirror_descent_adaptive_stepsize_apply_nonzero
If the chosen subgradient is nonzero at iteration `k`, the adaptive stepsize rule is
`√(2σ) / (‖g_k‖ √(k + 1))`. -/
#check (_root_.mirror_descent_adaptive_stepsize_apply_nonzero :
  ∀ {E : Type u} [NormedAddCommGroup E] (Lf σ : ℝ) (g : ℕ → E) {k : ℕ} (hg : g k ≠ 0),
    mirror_descent_adaptive_stepsize Lf σ g k =
      Real.sqrt (2 * σ) / (‖g k‖ * Real.sqrt ((k : ℝ) + 1)))
