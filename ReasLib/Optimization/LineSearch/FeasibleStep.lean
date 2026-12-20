/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.Convex.FirstOrder.Gradient
public import ReasLib.Optimization.LineSearch.ArmijoBacktracking
public import ReasLib.Optimization.LineSearch.DescentDirection
public import ReasLib.Optimization.LineSearch.Profile
public import ReasLib.Optimization.Optimality.FeasibleDirection

/-!
# Exact and Armijo steps along feasible directions

An exact feasible step minimizes the ray profile over the positive parameters
that stay in the constraint set. A feasible direction with negative initial
slope yields a strictly improving feasible step. For a differentiable convex
objective on a convex feasible set, such directions exist precisely at
nonminimizing feasible points.

The feasible-point Armijo rule requires a feasible trial that satisfies
sufficient decrease and a doubled trial that fails the combined test.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

namespace LineSearch

section ExactStep

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The positive parameters on the ray from `x` in direction `d` whose trial points lie in `X`. -/
def positiveFeasibleSteps (x d : E) (X : Set E) : Set ℝ :=
  {a : ℝ | 0 < a ∧ x + a • d ∈ X}

/-- A parameter belongs to the positive feasible steps exactly when it is positive and its
trial point lies in `X`. -/
theorem mem_positiveFeasibleSteps_iff (x d : E) (X : Set E) (a : ℝ) :
    a ∈ positiveFeasibleSteps x d X ↔ 0 < a ∧ x + a • d ∈ X :=
  Iff.rfl

/-- An exact feasible step follows a feasible direction, has positive parameter and a trial point
in `X`, and minimizes the affine-ray objective among all positive feasible steps. -/
def IsFeasibleExactStep (f : E → ℝ) (X : Set E) (x d : E) (a : ℝ) : Prop :=
  IsFeasibleDirectionAt X x d ∧
    a ∈ positiveFeasibleSteps x d X ∧
      IsMinOn (LineSearch.profile f x d) (positiveFeasibleSteps x d X) a

/-- A step is exact and feasible precisely when the direction is feasible at `x`, the parameter
is a positive feasible step, and it minimizes the ray objective over all such steps. -/
theorem isFeasibleExactStep_iff (f : E → ℝ) (X : Set E) (x d : E) (a : ℝ) :
    IsFeasibleExactStep f X x d a ↔
      IsFeasibleDirectionAt X x d ∧
        a ∈ positiveFeasibleSteps x d X ∧
          IsMinOn (LineSearch.profile f x d) (positiveFeasibleSteps x d X) a :=
  Iff.rfl

namespace IsFeasibleExactStep

variable {f : E → ℝ} {X : Set E} {x d : E} {a : ℝ}

/-- An exact feasible step is based at a point in `X`. -/
theorem mem_base (h : IsFeasibleExactStep f X x d a) : x ∈ X :=
  IsFeasibleDirectionAt.mem h.1

/-- An exact feasible step has positive parameter. -/
theorem pos (h : IsFeasibleExactStep f X x d a) : 0 < a :=
  h.2.1.1

/-- The trial point of an exact feasible step lies in `X`. -/
theorem add_smul_mem (h : IsFeasibleExactStep f X x d a) : x + a • d ∈ X :=
  h.2.1.2

/-- An exact feasible step minimizes the affine-ray profile over the positive feasible steps. -/
theorem isMinOn (h : IsFeasibleExactStep f X x d a) :
    IsMinOn (LineSearch.profile f x d) (positiveFeasibleSteps x d X) a :=
  h.2.2

end IsFeasibleExactStep

end ExactStep

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A feasible gradient descent direction is nonzero, stays in `X` on a positive initial
segment from `x`, and has a strictly negative pairing with the objective gradient at `x`. -/
def IsFeasibleGradientDescent (f : E → ℝ) (x : E) (X : Set E) (d : E) : Prop :=
  IsFeasibleDirectionAt X x d ∧ inner ℝ (gradient f x) d < 0

/-- The direction paired with the objective gradient is strictly negative. -/
theorem IsFeasibleGradientDescent.descent
    {f : E → ℝ} {x d : E} {X : Set E}
    (h : IsFeasibleGradientDescent f x X d) : inner ℝ d (gradient f x) < 0 := by
  rw [real_inner_comm (gradient f x) d]
  exact h.2

/-- A feasible gradient descent direction is both a feasible direction of `X` and a strict
descent direction for `f` at `xk`. -/
theorem isFeasibleGradientDescent_iff_feasible_and_descent
    (f : E → ℝ) (xk d : E) (X : Set E) :
    IsFeasibleGradientDescent f xk X d ↔
      IsFeasibleDirectionAt X xk d ∧ IsDescentDirectionAt f xk d :=
  Iff.rfl

/-- A feasible descent direction is based at a feasible point. -/
theorem IsFeasibleGradientDescent.mem_base
    {f : E → ℝ} {xk d : E} {X : Set E}
    (h : IsFeasibleGradientDescent f xk X d) :
    xk ∈ X :=
  IsFeasibleDirectionAt.mem h.1

/-- A feasible descent direction forces the objective to be differentiable at its base point. -/
theorem IsFeasibleGradientDescent.differentiableAt
    {f : E → ℝ} {xk d : E} {X : Set E}
    (h : IsFeasibleGradientDescent f xk X d) :
    DifferentiableAt ℝ f xk :=
  ((isFeasibleGradientDescent_iff_feasible_and_descent f xk d X).mp h).2.differentiableAt

/-- A feasible gradient descent direction is nonzero, stays in `X` along a closed initial ray
segment of positive length, and has a strictly negative pairing with the objective gradient. -/
theorem isFeasibleGradientDescent_iff
    (f : E → ℝ) (xk d : E) (X : Set E) :
    IsFeasibleGradientDescent f xk X d ↔
      d ≠ 0 ∧
        (∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, xk + t • d ∈ X) ∧
          inner ℝ d (gradient f xk) < 0 := by
  rw [isFeasibleGradientDescent_iff_feasible_and_descent, isFeasibleDirectionAt_iff,
    isDescentDirectionAt_iff, real_inner_comm (gradient f xk) d, and_assoc]

/-- The feasible descent directions for `f` at `xk` are the intersection of the feasible
directions of `X` and the descent directions for `f` at `xk`. -/
def feasibleDescentDirections (f : E → ℝ) (xk : E) (X : Set E) : Set E :=
  feasibleDirections xk X ∩ descentDirections f xk

/-- A direction belongs to `feasibleDescentDirections f xk X` exactly when it is a feasible
gradient descent direction for `f` in `X` at `xk`. -/
theorem mem_feasibleDescentDirections_iff
    (f : E → ℝ) (xk d : E) (X : Set E) :
    d ∈ feasibleDescentDirections f xk X ↔ IsFeasibleGradientDescent f xk X d := by
  rw [feasibleDescentDirections, Set.mem_inter_iff, mem_feasibleDirections_iff,
    isFeasibleGradientDescent_iff_feasible_and_descent, mem_descentDirections_iff,
    isDescentDirectionAt_iff, real_inner_comm d (gradient f xk)]

/-- A feasible descent direction yields a positive feasible step with strictly smaller objective
value. -/
theorem IsFeasibleGradientDescent.exists_feasible_improving_step
    {f : E → ℝ} {xk d : E} {X : Set E}
    (hd : IsFeasibleGradientDescent f xk X d) :
    ∃ α : ℝ, α > 0 ∧ xk + α • d ∈ X ∧ f (xk + α • d) < f xk := by
  obtain ⟨hfeas, hdesc⟩ := (isFeasibleGradientDescent_iff_feasible_and_descent f xk d X).mp hd
  rcases hfeas.small_segment_mem with ⟨δF, hδF, hfeasible⟩
  rcases hdesc.exists_localDecrease with ⟨δD, hδD, hdecrease⟩
  -- Use one half-sized step that lies inside both positive radii.
  let α : ℝ := min δF δD / 2
  have hmin_pos : 0 < min δF δD := by
    exact lt_min hδF hδD
  have hα_pos : 0 < α := by
    simpa [α] using half_pos hmin_pos
  have hα_lt_min : α < min δF δD := by
    simpa [α] using half_lt_self hmin_pos
  have hα_mem : α ∈ Set.Icc (0 : ℝ) δF := by
    -- The common step stays inside the feasible interval `[0, δF]`.
    refine ⟨le_of_lt hα_pos, ?_⟩
    exact le_trans hα_lt_min.le (min_le_left _ _)
  have hα_lt_δD : α < δD := by
    -- The same step also stays strictly inside the decrease interval `(0, δD)`.
    exact lt_of_lt_of_le hα_lt_min (min_le_right _ _)
  refine ⟨α, hα_pos, ?_, ?_⟩
  · -- Apply the feasible-ray witness at the common step.
    exact hfeasible α hα_mem
  · -- Apply the local-decrease witness at the same step.
    exact hdecrease α hα_pos hα_lt_δD

/-- A feasible descent direction yields a positive feasible step with strictly smaller objective
value. -/
theorem exists_feasible_improving_step_of_mem_feasibleDescentDirections
    (f : E → ℝ) {xk d : E} {X : Set E}
    (hd : d ∈ feasibleDescentDirections f xk X) :
    ∃ α : ℝ, α > 0 ∧ xk + α • d ∈ X ∧ f (xk + α • d) < f xk :=
  (mem_feasibleDescentDirections_iff f xk d X).mp hd |>.exists_feasible_improving_step

/-- At a point `x` in a convex set `X`, a convex objective `f` differentiable at `x`
admits a feasible gradient descent direction exactly when `x` fails to minimize `f` on `X`. -/
theorem exists_feasibleGradientDescent_iff_not_isMinOn
    (f : E → ℝ) {x : E} {X : Set E}
    (hx : x ∈ X) (hX : Convex ℝ X) (hf : ConvexOn ℝ X f)
    (hfdiff : DifferentiableAt ℝ f x) :
    (∃ d, IsFeasibleGradientDescent f x X d) ↔ ¬ IsMinOn f X x := by
  constructor
  · rintro ⟨d, hd⟩ hmin
    obtain ⟨α, _, hxα, hlt⟩ := hd.exists_feasible_improving_step
    exact not_lt_of_ge ((isMinOn_iff.mp hmin) _ hxα) hlt
  · intro hnotmin
    rw [isMinOn_iff] at hnotmin
    push Not at hnotmin
    obtain ⟨y, hy, hfyx⟩ := hnotmin
    have hyx : y ≠ x := by
      intro heq
      subst y
      exact lt_irrefl _ hfyx
    refine ⟨y - x, (isFeasibleGradientDescent_iff_feasible_and_descent f x (y - x) X).mpr ?_⟩
    refine ⟨hX.isFeasibleDirectionAt_sub hx hy hyx, ?_⟩
    rw [isDescentDirectionAt_iff, real_inner_comm (y - x) (gradient f x)]
    exact ConvexOn.inner_sub_gradient_lt_zero_of_lt f hx hy hf hfdiff hfyx

/-- For a convex objective `f` differentiable at a feasible point `x` of a convex set `X`,
the set `feasibleDescentDirections f x X` contains a direction exactly when `x` fails
to minimize `f` on `X`. -/
theorem exists_mem_feasibleDescentDirections_iff_not_isMinOn
    (f : E → ℝ) {x : E} {X : Set E}
    (hx : x ∈ X) (hX : Convex ℝ X) (hf : ConvexOn ℝ X f)
    (hfdiff : DifferentiableAt ℝ f x) :
    (∃ d, d ∈ feasibleDescentDirections f x X) ↔ ¬ IsMinOn f X x := by
  simpa only [mem_feasibleDescentDirections_iff] using
    exists_feasibleGradientDescent_iff_not_isMinOn f hx hX hf hfdiff

end GradientDescent

end LineSearch

section FeasibleArmijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A trial is accepted when its point lies in `X` and it satisfies the Armijo sufficient-decrease
test along `d` at `xk` using the objective gradient. -/
def feasiblePointArmijoAccepts
    (f : E → ℝ) (X : Set E)
    (c1 : ℝ) (xk d : E) (α : ℝ) : Prop :=
  xk + α • d ∈ X ∧
    armijoBacktrackingAccepts f c1 xk (gradient f xk : E) d α

/-- A trial is accepted exactly when its point lies in `X` and the gradient-based Armijo test holds. -/
theorem feasiblePointArmijoAccepts_iff
    (f : E → ℝ) (X : Set E)
    (c1 : ℝ) (xk d : E) (α : ℝ) :
    feasiblePointArmijoAccepts f X c1 xk d α ↔
      xk + α • d ∈ X ∧
        armijoBacktrackingAccepts f c1 xk (gradient f xk : E) d α :=
  Iff.rfl

/-- A feasible Armijo trial is characterized by trial point membership and the sufficient-decrease
inequality expressed using the directional gradient pairing. -/
theorem feasiblePointArmijoAccepts_iff_step_mem_and_armijo
    (f : E → ℝ) (X : Set E)
    (c1 : ℝ) (xk d : E) (α : ℝ) :
    feasiblePointArmijoAccepts f X c1 xk d α ↔
      xk + α • d ∈ X ∧
        f (xk + α • d) ≤ f xk + c1 * α * inner ℝ d (gradient f xk) := by
  rw [feasiblePointArmijoAccepts_iff, armijoBacktrackingAccepts_iff,
    real_inner_comm (gradient f xk) d]

/-- A feasible point Armijo step has coefficient `c1 ∈ (0, 1)`, a feasible gradient descent
direction at `xk`, and a positive step length `α`. Its trial passes the combined feasibility
and Armijo test, while the trial at `2 * α` fails that test. -/
structure IsFeasiblePointArmijoStep
    (f : E → ℝ) (X : Set E)
    (xk d : E) (c1 α : ℝ) : Prop where
  toIsFeasibleDescentDirection : LineSearch.IsFeasibleGradientDescent f xk X d
  c1_mem : c1 ∈ Set.Ioo (0 : ℝ) 1
  alpha_pos : 0 < α
  accepted : feasiblePointArmijoAccepts f X c1 xk d α
  double_not_accepted : ¬ feasiblePointArmijoAccepts f X c1 xk d (2 * α)

/-- A feasible gradient descent direction, an Armijo coefficient in `(0, 1)`, and a positive
step passing the trial test with a rejected doubled trial certify a feasible point Armijo step. -/
def IsFeasiblePointArmijoStep.of_accepts_rejects
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ}
    (hd : LineSearch.IsFeasibleGradientDescent f xk X d)
    (hc1 : c1 ∈ Set.Ioo (0 : ℝ) 1) (hα : 0 < α)
    (haccepted : feasiblePointArmijoAccepts f X c1 xk d α)
    (hdouble : ¬ feasiblePointArmijoAccepts f X c1 xk d (2 * α)) :
    IsFeasiblePointArmijoStep f X xk d c1 α :=
  { toIsFeasibleDescentDirection := hd
    c1_mem := hc1
    alpha_pos := hα
    accepted := haccepted
    double_not_accepted := hdouble }

/-- Any two certifications of the same feasible point Armijo step are equal. -/
theorem IsFeasiblePointArmijoStep.subsingleton
    (f : E → ℝ) (X : Set E) (xk d : E) (c1 α : ℝ) :
    Subsingleton (IsFeasiblePointArmijoStep f X xk d c1 α) := inferInstance

/-- A feasible point Armijo step lands in `X`. -/
theorem IsFeasiblePointArmijoStep.step_mem
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ}
    (h : IsFeasiblePointArmijoStep f X xk d c1 α) :
    xk + α • d ∈ X :=
  h.accepted.1

/-- A feasible point Armijo step satisfies the Armijo inequality at `α`. -/
theorem IsFeasiblePointArmijoStep.armijo
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ}
    (h : IsFeasiblePointArmijoStep f X xk d c1 α) :
    f (xk + α • d) ≤ f xk + c1 * α * inner ℝ d (gradient f xk) :=
  ((feasiblePointArmijoAccepts_iff_step_mem_and_armijo f X c1 xk d α).mp h.accepted).2

/-- If the doubled step is feasible, then its Armijo inequality fails strictly. -/
theorem IsFeasiblePointArmijoStep.double_lt_of_mem
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ}
    (h : IsFeasiblePointArmijoStep f X xk d c1 α) :
    xk + (2 * α) • d ∈ X →
      f (xk + (2 * α) • d) > f xk + c1 * (2 * α) * inner ℝ d (gradient f xk) := by
  intro hdouble
  have hnot :
      ¬ f (xk + (2 * α) • d) ≤ f xk + c1 * (2 * α) * inner ℝ d (gradient f xk) := by
    intro harmijo
    have haccept :
        feasiblePointArmijoAccepts f X c1 xk d (2 * α) :=
      (feasiblePointArmijoAccepts_iff_step_mem_and_armijo f X c1 xk d (2 * α)).2
        ⟨hdouble, harmijo⟩
    exact h.double_not_accepted haccept
  exact lt_of_not_ge hnot

/-- A feasible point Armijo step is equivalent to the coefficient and step bounds, feasible gradient
descent, acceptance at `α`, and rejection at `2 * α`. -/
theorem isFeasiblePointArmijoStep_iff
    {f : E → ℝ} {X : Set E} {xk d : E} {c1 α : ℝ} :
    IsFeasiblePointArmijoStep f X xk d c1 α ↔
      c1 ∈ Set.Ioo (0 : ℝ) 1 ∧
        LineSearch.IsFeasibleGradientDescent f xk X d ∧
          0 < α ∧
            feasiblePointArmijoAccepts f X c1 xk d α ∧
              ¬ feasiblePointArmijoAccepts f X c1 xk d (2 * α) := by
  constructor
  · intro h
    exact
      ⟨h.c1_mem, h.toIsFeasibleDescentDirection, h.alpha_pos, h.accepted,
        h.double_not_accepted⟩
  · rintro ⟨hc1, hd, hα, haccepted, hdouble⟩
    exact IsFeasiblePointArmijoStep.of_accepts_rejects hd hc1 hα haccepted hdouble

end FeasibleArmijo
