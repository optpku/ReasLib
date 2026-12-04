/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ReasLib.Analysis.Calculus.DerivativeSign
public import ReasLib.Analysis.Calculus.Gradient.LineDeriv
public import ReasLib.Optimization.LineSearch.Profile

/-!
# Local descent directions and gradient tests

A direction gives strict local descent when every sufficiently small positive
step lowers the objective. Pairing the direction with the gradient gives the
initial slope of the line-search profile. A negative slope gives local descent,
so the negative gradient is a descent direction at every differentiable point
with nonzero gradient.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

noncomputable section

namespace LineSearch

universe u

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/-- A search direction `p_v` is a descent direction for `J` at `f_v` when there
exists `δ > 0` such that
`J (f_v + τ • p_v) < J f_v` for every `τ` with `0 < τ < δ`. -/
def IsLocalDescentDirection (J : X → ℝ) (f_v p_v : X) : Prop :=
  ∃ δ > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ < δ → profile J f_v p_v τ < profile J f_v p_v 0

/-- A local descent direction is characterized by the inequality
`J (f_v + τ • p_v) < J f_v` for all sufficiently small positive `τ`. -/
theorem isLocalDescentDirection_iff {J : X → ℝ} {f_v p_v : X} :
    IsLocalDescentDirection J f_v p_v ↔
      ∃ δ > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ < δ → J (f_v + τ • p_v) < J f_v := by
  constructor
  · rintro ⟨δ, hδ, hdesc⟩
    refine ⟨δ, hδ, ?_⟩
    intro τ hτ hτδ
    simpa [profile_apply] using hdesc hτ hτδ
  · rintro ⟨δ, hδ, hdesc⟩
    refine ⟨δ, hδ, ?_⟩
    intro τ hτ hτδ
    simpa [profile_apply] using hdesc hτ hτδ

/-- A direction `s` is a local ascent direction for `g` at `x` when every sufficiently
small positive step along `s` strictly increases the objective. -/
@[expose]
def IsLocalAscentDirection (g : X → ℝ) (x s : X) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∀ ⦃t : ℝ⦄, 0 < t → t < ε → g (x + t • s) > g x

/-- Local ascent along `s` is equivalent to strict increase at every positive step
below some positive threshold. -/
theorem isLocalAscentDirection_iff {g : X → ℝ} {x s : X} :
    IsLocalAscentDirection g x s ↔
      ∃ ε : ℝ, 0 < ε ∧
        ∀ ⦃t : ℝ⦄, 0 < t → t < ε → g (x + t • s) > g x :=
  Iff.rfl

/-- A direction gives strict local descent for `g` if and only if it gives strict
local ascent for the negated objective. -/
theorem isLocalDescentDirection_iff_neg_ascent {g : X → ℝ} {x s : X} :
    IsLocalDescentDirection g x s ↔ IsLocalAscentDirection (fun y ↦ -g y) x s := by
  simp only [isLocalDescentDirection_iff, isLocalAscentDirection_iff, neg_lt_neg_iff]

/-- A local descent direction supplies a positive threshold below which each positive
step gives a strict decrease. -/
theorem IsLocalDescentDirection.exists_pos {g : X → ℝ} {x s : X}
    (hs : IsLocalDescentDirection g x s) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < ε → g (x + t • s) < g x :=
  isLocalDescentDirection_iff.mp hs

/-- Strict decrease at every positive step below a positive threshold makes `s` a
local descent direction for `g` at `x`. -/
theorem IsLocalDescentDirection.of_exists_pos {g : X → ℝ} {x s : X}
    (hs : ∃ ε : ℝ, 0 < ε ∧
      ∀ ⦃t : ℝ⦄, 0 < t → t < ε → g (x + t • s) < g x) :
    IsLocalDescentDirection g x s :=
  isLocalDescentDirection_iff.mpr hs

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `g` is a gradient of `J` at `f_v`, the line-search profile in direction
`p_v` has derivative `inner ℝ g p_v` at `0`. -/
lemma hasDerivAt_profile_zero_of_gradient {J : H → ℝ} {f_v g p_v : H}
    (hJ : HasGradientAt J g f_v) :
    HasDerivAt (profile J f_v p_v) (inner ℝ g p_v) 0 := by
  have hprofile : profile J f_v p_v = fun τ : ℝ ↦ J (f_v + τ • p_v) := by
    funext τ
    exact profile_apply J f_v p_v τ
  rw [hprofile]
  simpa only [HasLineDerivAt] using hJ.hasLineDerivAt p_v

/-- A negative inner product with an explicit gradient witness produces a
descent direction. -/
theorem isLocalDescentDirection_of_hasGradientAt_neg {J : H → ℝ} {f_v g p_v : H}
    (hJ : HasGradientAt J g f_v) (hneg : inner ℝ g p_v < 0) :
    IsLocalDescentDirection J f_v p_v := by
  -- Reduce the descent-direction claim to strict decrease of the scalar profile.
  exact (hasDerivAt_profile_zero_of_gradient (p_v := p_v) hJ).exists_right_lt_of_neg hneg

/-- If `J` is differentiable at `f_v` and
`inner ℝ (gradient J f_v) p_v < 0`, then `p_v` is a descent direction for `J`
at `f_v`. -/
theorem isLocalDescentDirection_of_inner_gradient_neg {J : H → ℝ} {f_v p_v : H}
    (hJ : DifferentiableAt ℝ J f_v) (hneg : inner ℝ (gradient J f_v) p_v < 0) :
    IsLocalDescentDirection J f_v p_v := by
  -- Specialize the explicit-gradient theorem to the canonical gradient.
  exact isLocalDescentDirection_of_hasGradientAt_neg hJ.hasGradientAt hneg

/-- If `J` is continuously differentiable and `inner ℝ (gradient J f_v) p_v < 0`,
then `p_v` is a local descent direction for `J` at `f_v`. -/
theorem isLocalDescentDirection_of_contDiff_inner_gradient_neg {J : H → ℝ} {f_v p_v : H}
    (hJ : ContDiff ℝ 1 J) (h36 : inner ℝ (gradient J f_v) p_v < 0) :
    IsLocalDescentDirection J f_v p_v :=
  isLocalDescentDirection_of_inner_gradient_neg hJ.contDiffAt.differentiableAt_one h36

/-- If `J` is differentiable at `f_v` and `gradient J f_v ≠ 0`, the steepest-descent
direction `-gradient J f_v` is a local descent direction. -/
theorem negGradient_isLocalDescentDirection {J : H → ℝ} {f_v : H}
    (hJ : DifferentiableAt ℝ J f_v) (hgrad : gradient J f_v ≠ 0) :
    IsLocalDescentDirection J f_v (-gradient J f_v) := by
  -- Compute the directional derivative sign of the negative-gradient direction.
  have hself : 0 < inner ℝ (gradient J f_v) (gradient J f_v) := real_inner_self_pos.2 hgrad
  have hneg : inner ℝ (gradient J f_v) (-gradient J f_v) < 0 := by
    simpa [inner_neg_right] using neg_lt_zero.mpr hself
  exact isLocalDescentDirection_of_inner_gradient_neg hJ hneg

end LineSearch
