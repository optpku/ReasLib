/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.GradientDescent.PositiveLineSearch

/-!
# Steepest-descent iterates and exact line search

The steepest-descent trajectory starts at an initial guess and updates it along
the negative gradient with the given step sizes. An exact line search chooses
a positive minimizer of the line-search profile at each iterate over the open
positive ray.
-/

public section

noncomputable section

universe u

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap03.Algorithm_3_1_1 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Algorithm_3_1_1.Iterates
The steepest-descent iterates generated from the initial guess `f0` and the
step-size sequence `τ`.
-/
#check (_root_.gradient_method : (H → ℝ) → (ℕ → ℝ) → H → ℕ → H)

/- The search direction at `f` is `-gradient J f`. -/
#check (_root_.GradientDescent.direction : (H → ℝ) → H → H)

/- One update sends `f` to `f + τ • direction J f`. -/
#check (_root_.GradientDescent.update : (H → ℝ) → ℝ → H → H)

#check (_root_.GradientDescent.IsPositiveExactLineSearch : (H → ℝ) → (ℕ → ℝ) → H → Prop)

#check (_root_.gradient_method_zero :
  ∀ (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H), gradient_method J τ f0 0 = f0)

/- This subtraction form is the forward-Euler step for the negative-gradient flow. -/
#check (_root_.GradientDescent.update_eq_sub_smul_gradient :
  ∀ (J : H → ℝ) (τ : ℝ) (f : H),
    GradientDescent.update J τ f = f - τ • gradient J f)

#check (_root_.GradientDescent.gradient_method_succ_eq_update :
  ∀ (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) (v : ℕ),
    gradient_method J τ f0 (v + 1) =
      GradientDescent.update J (τ v) (gradient_method J τ f0 v))

/- The starting value and the affine update recurrence characterize the whole sequence. -/
#check (_root_.GradientDescent.recurrence_iff_eq_gradient_method :
  ∀ (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) (f : ℕ → H),
    ((f 0 = f0) ∧ ∀ v : ℕ, f (v + 1) = GradientDescent.update J (τ v) (f v)) ↔
      f = gradient_method J τ f0)

#check (_root_.GradientDescent.isPositiveExactLineSearch_iff :
  ∀ (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H),
    GradientDescent.IsPositiveExactLineSearch J τ f0 ↔
      ∀ v, LineSearch.IsExactStep J (gradient_method J τ f0 v)
        (GradientDescent.direction J (gradient_method J τ f0 v)) (τ v))

end

namespace SteepestDescent

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The steepest-descent search direction at `f` is `-gradient J f`. -/
abbrev direction (J : H → ℝ) (f : H) : H :=
  GradientDescent.direction J f

/-- A single steepest-descent update sends `f` to `f + τ • direction J f`. -/
@[expose] def update (J : H → ℝ) (τ : ℝ) (f : H) : H :=
  f + τ • direction J f

/-- The steepest-descent iterates generated from the initial guess `f0` and the
step-size sequence `τ`. -/
@[expose] def iterates (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) : ℕ → H :=
  gradient_method J τ f0

/-- A step-size sequence `τ` is an exact line search for the steepest-descent
iterates of `J` from `f0` when, at each iteration `v`, the value `τ v`
is positive and minimizes the line-search profile over `Set.Ioi (0 : ℝ)`. -/
abbrev IsExactLineSearch (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) : Prop :=
  GradientDescent.IsPositiveExactLineSearch J τ f0

/-- The zeroth steepest-descent iterate is the initial guess `f0`. -/
@[simp] theorem iterates_zero (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) :
    iterates J τ f0 0 = f0 :=
  gradient_method_zero J τ f0

/-- A steepest-descent update is the forward-Euler step `f - τ • gradient J f`
for the gradient flow `df/dt = - gradient J f`. -/
theorem update_eq_sub_smul_gradient (J : H → ℝ) (τ : ℝ) (f : H) :
    update J τ f = f - τ • gradient J f :=
  GradientDescent.update_eq_sub_smul_gradient J τ f

/-- The successor iterate is obtained by applying the one-step steepest-descent
update with step size `τ v`. -/
@[simp] theorem iterates_succ (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) (v : ℕ) :
    iterates J τ f0 (v + 1) = update J (τ v) (iterates J τ f0 v) :=
  GradientDescent.gradient_method_succ_eq_update J τ f0 v

/-- A successor of the canonical trajectory applies the affine source update. -/
@[simp] theorem gradient_method_succ_eq_update
    (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) (v : ℕ) :
    gradient_method J τ f0 (v + 1) = update J (τ v) (gradient_method J τ f0 v) :=
  GradientDescent.gradient_method_succ_eq_update J τ f0 v

/-- Characterization of exact line search as the pointwise minimizer condition
on the positive line-search ray. -/
theorem isExactLineSearch_iff (J : H → ℝ) (τ : ℕ → ℝ) (f0 : H) :
    IsExactLineSearch J τ f0 ↔
      ∀ v,
        LineSearch.IsExactStep
          J
          (iterates J τ f0 v)
          (direction J (iterates J τ f0 v))
          (τ v) :=
  GradientDescent.isPositiveExactLineSearch_iff J τ f0

end SteepestDescent

-- Unfolding the source-facing iterates exposes the canonical recurrence.
attribute [simp] gradient_method_zero
