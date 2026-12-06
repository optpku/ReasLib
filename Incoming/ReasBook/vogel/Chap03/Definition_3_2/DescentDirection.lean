/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# Local descent directions

A direction gives strict local descent if every sufficiently small positive step
lowers the objective. A negative initial slope of the line-search profile
suffices, and the gradient gives this slope in a real Hilbert space.
-/

universe u

section

variable {X : Type u} [AddCommMonoid X] [Module ℝ X]

/- vogel | Chap03.Definition_3_2 | ComputationalMethodsInverseProblems_Vogel_2002.Chap03.Definition_3_2.DescentDirection
A search direction `p_v` is a descent direction for `J` at `f_v` when there
exists `δ > 0` such that every real `τ` with `0 < τ < δ` satisfies
`LineSearch.profile J f_v p_v τ < LineSearch.profile J f_v p_v 0`, or equivalently
`J (f_v + τ • p_v) < J f_v`.
-/
#check (_root_.LineSearch.IsLocalDescentDirection : (X → ℝ) → X → X → Prop)

/- The descent-direction predicate is equivalent to the textbook inequality
`J (f_v + τ • p_v) < J f_v` for all sufficiently small positive `τ`. -/
#check (_root_.LineSearch.isLocalDescentDirection_iff :
  ∀ {J : X → ℝ} {f_v p_v : X}, LineSearch.IsLocalDescentDirection J f_v p_v ↔
    ∃ δ > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ < δ → J (f_v + τ • p_v) < J f_v)

end

/- A negative scalar derivative at `0` implies `φ τ < φ 0` for every
sufficiently small positive `τ`. -/
#check (_root_.HasDerivAt.exists_right_lt_of_neg :
  ∀ {φ : ℝ → ℝ} {φ' : ℝ}, HasDerivAt φ φ' 0 → φ' < 0 →
    ∃ δ > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ < δ → φ τ < φ 0)

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- If `g` is a gradient of `J` at `f_v`, the line-search profile in direction
`p_v` has derivative `inner ℝ g p_v` at `0`. -/
#check (_root_.LineSearch.hasDerivAt_profile_zero_of_gradient :
  ∀ {J : H → ℝ} {f_v g p_v : H}, HasGradientAt J g f_v →
    HasDerivAt (LineSearch.profile J f_v p_v) (inner ℝ g p_v) 0)

/- If `g` is a gradient of `J` at `f_v` and its inner product with `p_v` is
negative, then `p_v` is a descent direction for `J` at `f_v`. -/
#check (_root_.LineSearch.isLocalDescentDirection_of_hasGradientAt_neg :
  ∀ {J : H → ℝ} {f_v g p_v : H}, HasGradientAt J g f_v → inner ℝ g p_v < 0 →
    LineSearch.IsLocalDescentDirection J f_v p_v)

/- If `J` is differentiable at `f_v` and
`inner ℝ (gradient J f_v) p_v < 0`, then `p_v` is a descent direction for `J`
at `f_v`. -/
#check (_root_.LineSearch.isLocalDescentDirection_of_inner_gradient_neg :
  ∀ {J : H → ℝ} {f_v p_v : H}, DifferentiableAt ℝ J f_v →
    inner ℝ (gradient J f_v) p_v < 0 → LineSearch.IsLocalDescentDirection J f_v p_v)

/- If `J` is differentiable at `f_v` and `gradient J f_v ≠ 0`, the steepest-descent
direction `-gradient J f_v` is a descent direction for `J` at `f_v`. -/
#check (_root_.LineSearch.negGradient_isLocalDescentDirection :
  ∀ {J : H → ℝ} {f_v : H}, DifferentiableAt ℝ J f_v → gradient J f_v ≠ 0 →
    LineSearch.IsLocalDescentDirection J f_v (-gradient J f_v))

end
