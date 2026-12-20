/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Gradient descent iterates

The gradient method starts from a prescribed point and subtracts the current step
size times the gradient at each iteration. The recurrence uniquely determines the
trajectory. With a constant step size, the iterates are repeated applications of the
same map, so a tail can be restarted from any iterate. The constant-step recurrence
is also the forward Euler discretization of the negative-gradient flow.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 1.
* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapters 3 and 8.
-/

@[expose] public section

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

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

/-- With constant step size `α`, the `k`th point of the gradient method is obtained by
iterating the map `x ↦ x - α • ∇ f x` exactly `k` times from `x0`. -/
theorem gradient_method_const_eq_iterate (f : E → ℝ) (α : ℝ) (x0 : E) (k : ℕ) :
    gradient_method f (fun _ ↦ α) x0 k = (fun x ↦ x - α • ∇ f x)^[k] x0 := by
  induction k with
  | zero =>
      simp only [gradient_method_zero, Function.iterate_zero_apply]
  | succ k hk =>
      simp only [gradient_method_succ, hk, Function.iterate_succ_apply']

/-- Restarting constant-step gradient descent at iterate `k` gives the original iterate
`k + j` after `j` more steps. -/
theorem gradient_method_const_restart (f : E → ℝ) (α : ℝ) (x0 : E) (k j : ℕ) :
    gradient_method f (fun _ ↦ α) (gradient_method f (fun _ ↦ α) x0 k) j =
      gradient_method f (fun _ ↦ α) x0 (k + j) := by
  simp only [gradient_method_const_eq_iterate]
  rw [Nat.add_comm k j, Function.iterate_add_apply]

end

namespace GradientDescent

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The steepest-descent search direction at `f` is `-gradient J f`. -/
def direction (J : E → ℝ) (f : E) : E :=
  -gradient J f

/-- A single steepest-descent update sends `f` to `f + τ • direction J f`. -/
def update (J : E → ℝ) (τ : ℝ) (f : E) : E :=
  f + τ • direction J f

/-- The affine update adds the step size times the search direction to the current point. -/
theorem update_apply (J : E → ℝ) (τ : ℝ) (f : E) :
    update J τ f = f + τ • direction J f :=
  rfl

/-- A steepest-descent update is the forward-Euler step `f - τ • gradient J f`
for the gradient flow `df/dt = - gradient J f`. -/
theorem update_eq_sub_smul_gradient (J : E → ℝ) (τ : ℝ) (f : E) :
    update J τ f = f - τ • gradient J f := by
  simp [update, direction, sub_eq_add_neg]

/-- The successor iterate is obtained by applying the one-step steepest-descent
update with step size `τ v`. -/
theorem gradient_method_succ_eq_update (J : E → ℝ) (τ : ℕ → ℝ) (f0 : E) (v : ℕ) :
    gradient_method J τ f0 (v + 1) = update J (τ v) (gradient_method J τ f0 v) := by
  rw [gradient_method_succ, update_eq_sub_smul_gradient]

/-- A sequence is the steepest-descent iterate sequence for `J`, step sizes
`τ`, and initial value `f0` exactly when it has the same initial value and
follows the steepest-descent update recurrence. -/
theorem recurrence_iff_eq_gradient_method
    (J : E → ℝ) (τ : ℕ → ℝ) (f0 : E) (f : ℕ → E) :
    ((f 0 = f0) ∧ ∀ v : ℕ, f (v + 1) = update J (τ v) (f v)) ↔
      f = gradient_method J τ f0 := by
  constructor
  · rintro ⟨h0, hsucc⟩
    funext v
    induction v with
    | zero =>
        rw [gradient_method_zero]
        exact h0
    | succ v hv =>
        rw [hsucc, gradient_method_succ_eq_update, hv]
  · rintro rfl
    exact ⟨gradient_method_zero J τ f0, gradient_method_succ_eq_update J τ f0⟩

/-- A sequence starts at `f0` and follows the forward-Euler recurrence
`f (v + 1) = f v - Δt • gradient T (f v)` exactly when it is the gradient descent
sequence for `T` starting at `f0` with constant step size `Δt`. -/
theorem forwardEuler_iff_eq_gradient_method
    (T : E → ℝ) (Δt : ℝ) (f0 : E) (f : ℕ → E) :
    ((f 0 = f0) ∧ ∀ v : ℕ, f (v + 1) = f v - Δt • gradient T (f v)) ↔
      f = gradient_method T (fun _ ↦ Δt) f0 := by
  simpa [update_eq_sub_smul_gradient] using
    (recurrence_iff_eq_gradient_method T (fun _ ↦ Δt) f0 f)

end GradientDescent
