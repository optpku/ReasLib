/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
public import ReasLib.Analysis.Calculus.Gradient.CriticalPoint
public import ReasLib.Analysis.Convex.Hessian.SecondDerivative
public import ReasLib.Analysis.Normed.LocalMin
import ReasLib.Analysis.Convex.FirstOrder.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Second-order conditions for local minima

A twice continuously differentiable real function has nonnegative second
derivative at a local minimum. Restriction to affine lines gives the
corresponding nonnegativity of the Hessian quadratic form on a real normed
space, including at a local minimizer on an open domain.

On a finite-dimensional real inner-product space, positivity of the Hessian
in every nonzero direction yields strict convexity near the point. Combined
with criticality, or equivalently a vanishing gradient under the regularity
hypothesis, this gives a strict local minimum.
-/

public section

open scoped Topology

namespace ReasLib

/-- A real function that is `C²` at a local minimizer has nonnegative second derivative there. -/
theorem iteratedDeriv_two_nonneg_of_isLocalMin
    (g : ℝ → ℝ) (x : ℝ) (hC2 : ContDiffAt ℝ 2 g x) (hmin : IsLocalMin g x) :
    0 ≤ iteratedDeriv 2 g x := by
  by_contra hnonneg
  have hneg : iteratedDeriv 2 g x < 0 := lt_of_not_ge hnonneg
  -- Convert the negative second derivative into the derivative-test hypothesis.
  have hderivZero : deriv g x = 0 := hmin.deriv_eq_zero
  have hsecondNeg : deriv (deriv g) x < 0 := by
    simpa [iteratedDeriv_succ', iteratedDeriv_one] using hneg
  have hmax : IsLocalMax g x := by
    -- The scalar second-derivative test turns the negative curvature into a local maximum.
    exact isLocalMax_of_deriv_deriv_neg hsecondNeg hderivZero hC2.continuousAt
  have heq : g =ᶠ[nhds x] fun _ ↦ g x := by
    -- Having both a local minimum and a local maximum forces local constancy.
    simpa [IsLocalMin, IsLocalMax] using
      eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hzero : iteratedDeriv 2 g x = 0 := by
    -- Eventual equality lets us replace `g` by the constant germ near `x`.
    have hiter : iteratedDeriv 2 g x = iteratedDeriv 2 (fun _ ↦ g x) x :=
      Filter.EventuallyEq.iteratedDeriv_eq 2 heq
    calc
      iteratedDeriv 2 g x = iteratedDeriv 2 (fun _ ↦ g x) x := hiter
      _ = 0 := by
        simpa using (iteratedDeriv_const (n := 2) (c := g x) (x := x))
  rw [hzero] at hneg
  exact (lt_irrefl (0 : ℝ)) hneg

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a real-valued function on a real normed space that is `C²` at a local minimizer
`xStar`, the Hessian quadratic form `(iteratedFDeriv ℝ 2 f xStar) ![y, y]` is nonnegative
in every direction `y`. -/
theorem iteratedFDeriv_two_nonneg_of_isLocalMin
    (f : E → ℝ) (xStar : E) (hC2 : ContDiffAt ℝ 2 f xStar) (hmin : IsLocalMin f xStar)
    (y : E) : 0 ≤ (iteratedFDeriv ℝ 2 f xStar) ![y, y] := by
  let γ : ℝ → E := fun t => xStar + t • y
  have hγ₀ : γ 0 = xStar := by simp [γ]
  have hγC2 : ContDiffAt ℝ 2 γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul_const y)
  -- The affine restriction preserves both regularity and local minimality at zero.
  have hC2At : ContDiffAt ℝ 2 f (γ 0) := by simpa only [hγ₀] using hC2
  have hLineC2 : ContDiffAt ℝ 2 (f ∘ γ) 0 := hC2At.comp 0 hγC2
  have hminAt : IsLocalMin f (γ 0) := hγ₀.symm ▸ hmin
  have hLineMin : IsLocalMin (f ∘ γ) 0 := hminAt.comp_continuous hγC2.continuousAt
  have hScalar := iteratedDeriv_two_nonneg_of_isLocalMin (f ∘ γ) 0 hLineC2 hLineMin
  -- The scalar second derivative is the Hessian quadratic form in direction `y`.
  change 0 ≤ secondDirectionalDerivative f xStar y at hScalar
  rw [secondDirectionalDerivative_eq_iteratedFDeriv hC2] at hScalar
  exact hScalar

/-- If a real-valued function is `C²` on an open set `D` in a real normed space, then its
Hessian quadratic form is nonnegative in every direction at any local minimizer `xStar ∈ D`
of the function on `D`. -/
theorem iteratedFDeriv_two_nonneg_of_isLocalMinOn
    (D : Set E) (f : E → ℝ) (xStar : E)
    (hD_open : IsOpen D) (hxStar : xStar ∈ D) (hC2 : ContDiffOn ℝ 2 f D)
    (hmin : IsLocalMinOn f D xStar) (y : E) :
    0 ≤ (iteratedFDeriv ℝ 2 f xStar) ![y, y] := by
  have hD_nhds : D ∈ nhds xStar := hD_open.mem_nhds hxStar
  have hC2At : ContDiffAt ℝ 2 f xStar := hC2.contDiffAt hD_nhds
  have hlocal : IsLocalMin f xStar := hmin.isLocalMin hD_nhds
  exact iteratedFDeriv_two_nonneg_of_isLocalMin f xStar hC2At hlocal y

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A critical point at the center of a ball of strict convexity has strictly smaller
function value than every other point in the ball. -/
private theorem lt_of_strictConvexOn_ball_of_isCriticalPoint
    {f : E → ℝ} {xStar y : E} {δ : ℝ}
    (hy : y ∈ Metric.ball xStar δ) (hxy : y ≠ xStar)
    (hStrict : StrictConvexOn ℝ (Metric.ball xStar δ) f)
    (hCrit : IsCriticalPoint ℝ f xStar) :
    f xStar < f y := by
  have hδ : 0 < δ := dist_nonneg.trans_lt (Metric.mem_ball.mp hy)
  have hx : xStar ∈ Metric.ball xStar δ := Metric.mem_ball_self hδ
  simpa only [hCrit.gradient_eq_zero, inner_zero_left, add_zero] using
    hStrict.gradient_support_of_differentiableAt hCrit.differentiableAt hx hy hxy

/-- A critical point of a real-valued function on a finite-dimensional real inner-product
space is a strict local minimizer if the function is `C²` there and its Hessian is positive
in every nonzero direction. -/
theorem isStrictLocalMin_of_isCriticalPoint_of_iteratedFDeriv_pos
    (f : E → ℝ) (xStar : E) (hC2 : ContDiffAt ℝ 2 f xStar)
    (hCrit : IsCriticalPoint ℝ f xStar)
    (hPosDef :
      ∀ y : E, y ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f xStar) ![y, y]) :
    IsStrictLocalMin f xStar := by
  by_cases hE : Subsingleton E
  · rw [isStrictLocalMin_iff_exists_forall_mem_ball]
    refine ⟨1, zero_lt_one, ?_⟩
    intro y _ hy
    exact (hy (hE.elim _ _)).elim
  · rcases exists_ball_strictConvexOn_of_iteratedFDeriv_pos
        (hNontrivial := not_subsingleton_iff_nontrivial.mp hE) f xStar hC2 hPosDef with
      ⟨δ, hδ, hStrict⟩
    rw [isStrictLocalMin_iff_exists_forall_mem_ball]
    refine ⟨δ, hδ, ?_⟩
    intro y hy hy_ne
    exact lt_of_strictConvexOn_ball_of_isCriticalPoint hy hy_ne hStrict hCrit

/-- A point of vanishing gradient for a real-valued function on a finite-dimensional real
inner-product space is a strict local minimizer if the function is `C²` there and its Hessian
is positive in every nonzero direction. -/
theorem isStrictLocalMin_of_gradient_eq_zero_of_iteratedFDeriv_pos
    (f : E → ℝ) (xStar : E) (hC2 : ContDiffAt ℝ 2 f xStar)
    (hGrad : gradient f xStar = 0)
    (hPosDef :
      ∀ y : E, y ≠ 0 → 0 < (iteratedFDeriv ℝ 2 f xStar) ![y, y]) :
    IsStrictLocalMin f xStar := by
  exact isStrictLocalMin_of_isCriticalPoint_of_iteratedFDeriv_pos f xStar hC2
    ((isCriticalPoint_iff_gradient_eq_zero f xStar).2
      ⟨hGrad, hC2.differentiableAt (by decide)⟩) hPosDef

end

end ReasLib
