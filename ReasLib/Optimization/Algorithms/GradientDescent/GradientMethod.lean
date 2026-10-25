/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradient-method sequence starts at `x0` and updates each current iterate by subtracting
the current stepsize times the gradient of `f` at that iterate. -/
def gradient_method (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => gradient_method f t x0 k - t k • ∇ f (gradient_method f t x0 k)

/-- The gradient-method sequence starts at the prescribed initial point. -/
theorem gradient_method_zero (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) :
    gradient_method f t x0 0 = x0 := by
  rfl

/-- One step of the gradient method subtracts the current stepsize times the gradient evaluated at
the current iterate. -/
theorem gradient_method_succ (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    gradient_method f t x0 (k + 1) =
      gradient_method f t x0 k - t k • ∇ f (gradient_method f t x0 k) := by
  rfl

end
