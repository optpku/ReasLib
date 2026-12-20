/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A vector `d` is a descent direction for `f` at `x` when its pairing with the
gradient, `inner ℝ (gradient f x) d`, is strictly negative. -/
@[expose]
def IsDescentDirectionAt (f : E → ℝ) (x d : E) : Prop :=
  inner ℝ (gradient f x) d < 0

/-- A descent direction at `x` has negative gradient pairing. -/
theorem IsDescentDirectionAt.inner_gradient_neg {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    inner ℝ (gradient f x) d < 0 :=
  h

/-- A descent direction at `x` is nonzero. -/
theorem IsDescentDirectionAt.direction_ne {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    d ≠ 0 := by
  intro hd
  simpa [hd] using h.inner_gradient_neg

/-- A descent direction at `x` forces the gradient at `x` to be nonzero. -/
theorem IsDescentDirectionAt.gradient_ne {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    gradient f x ≠ 0 := by
  intro hgrad
  simpa [hgrad] using h.inner_gradient_neg

/-- The objective `f` is differentiable at `x` whenever it has a direction of strictly
negative gradient pairing there. -/
theorem IsDescentDirectionAt.differentiableAt {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    DifferentiableAt ℝ f x := by
  by_contra hdiff
  exact h.gradient_ne (gradient_eq_zero_of_not_differentiableAt hdiff)

/-- A direction is a descent direction at `x` exactly when its gradient pairing is negative. -/
theorem isDescentDirectionAt_iff (f : E → ℝ) (x d : E) :
    IsDescentDirectionAt f x d ↔ inner ℝ (gradient f x) d < 0 :=
  Iff.rfl

/-- The negative gradient always has nonpositive
pairing with the gradient itself. -/
theorem inner_neg_gradient_nonpos (f : E → ℝ) (x : E) :
    inner ℝ (-gradient f x) (gradient f x) ≤ 0 := by
  rw [inner_neg_left]
  exact neg_nonpos.mpr real_inner_self_nonneg

/-- A nonzero gradient makes the negative gradient a
strict descent direction. -/
theorem isDescentDirectionAt_neg_gradient_of_gradient_ne (f : E → ℝ) (x : E)
    (hgrad : gradient f x ≠ 0) :
    IsDescentDirectionAt f x (-gradient f x) := by
  rw [isDescentDirectionAt_iff, inner_neg_right]
  exact neg_lt_zero.mpr (real_inner_self_pos.mpr hgrad)

/-- The set of all descent directions of the real-valued objective `f` at `x`. -/
@[expose]
def descentDirections (f : E → ℝ) (x : E) : Set E :=
  {d | IsDescentDirectionAt f x d}

/-- A direction `d` belongs to `descentDirections f x` exactly when the gradient
pairing `inner ℝ d (gradient f x)` is strictly negative. -/
theorem mem_descentDirections_iff (f : E → ℝ) (x d : E) :
    d ∈ descentDirections f x ↔ inner ℝ d (gradient f x) < 0 := by
  change IsDescentDirectionAt f x d ↔ inner ℝ d (gradient f x) < 0
  rw [isDescentDirectionAt_iff, real_inner_comm d (gradient f x)]

/-- For every direction `d`, at least one of `d` and `-d` has nonpositive gradient pairing. -/
theorem inner_gradient_nonpos_or_neg_nonpos (f : E → ℝ) (x d : E) :
    inner ℝ (gradient f x) d ≤ 0 ∨ inner ℝ (gradient f x) (-d) ≤ 0 := by
  rcases le_total (inner ℝ (gradient f x) d) 0 with h | h
  · exact Or.inl h
  · right
    rw [inner_neg_right]
    exact neg_nonpos.mpr h

/-- If the gradient pairing with `d` is nonzero, then one of `d` and `-d` is a strict descent
direction at `x`. -/
theorem isDescentDirectionAt_or_neg (f : E → ℝ) (x d : E)
    (h_nonorth : inner ℝ (gradient f x) d ≠ 0) :
    IsDescentDirectionAt f x d ∨ IsDescentDirectionAt f x (-d) := by
  rcases inner_gradient_nonpos_or_neg_nonpos f x d with h | h
  · left
    rcases eq_or_lt_of_le h with hEq | hlt
    · exact False.elim (h_nonorth hEq)
    · exact hlt
  · right
    have hneg_nonorth : inner ℝ (gradient f x) (-d) ≠ 0 := by
      simpa [inner_neg_right, neg_eq_zero] using h_nonorth
    rcases eq_or_lt_of_le h with hEq | hlt
    · exact False.elim (hneg_nonorth hEq)
    · exact hlt

/-- For a descent direction `d` of `f` at `x`, the centered slice
`α ↦ f (x + α • d) - f x` has derivative `inner ℝ (gradient f x) d` at zero. -/
private lemma descentSlice_hasDerivAt {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    HasDerivAt (fun α : ℝ => f (x + α • d) - f x) (inner ℝ (gradient f x) d) 0 :=
  (DifferentiableAt.hasDerivAt_line_inner_gradient f x d h.differentiableAt).sub_const (f x)

/-- A direction with strictly negative gradient pairing strictly decreases the objective
at every sufficiently small positive step. -/
theorem IsDescentDirectionAt.exists_localDecrease {f : E → ℝ} {x d : E}
    (h : IsDescentDirectionAt f x d) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ → f (x + α • d) < f x := by
  obtain ⟨δ, hδ, hneg⟩ :=
    exists_posInterval_lt_zero_of_hasDerivAt_neg_zero (descentSlice_hasDerivAt h)
      h.inner_gradient_neg (by simp)
  refine ⟨δ, hδ, ?_⟩
  intro α hα hαδ
  exact sub_neg.mp (hneg α hα hαδ)

/-- If the gradient pairing with `dk` is nonzero, one of the two directions `dk` and `-dk`
strictly decreases `f` at every sufficiently small positive step from `x`. -/
theorem exists_localDecrease_or_neg_of_gradient_nonorthogonal {f : E → ℝ} {x : E}
    (dk : E)
    (hNonorth : inner ℝ (gradient f x) dk ≠ 0) :
    (∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ → f (x + α • dk) < f x) ∨
      ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ → f (x + α • (-dk)) < f x :=
  (isDescentDirectionAt_or_neg f x dk hNonorth).imp
    IsDescentDirectionAt.exists_localDecrease
    IsDescentDirectionAt.exists_localDecrease

/-- In a descent direction, the line-search profile is strictly below its value at zero
at every sufficiently small positive step. -/
theorem IsDescentDirectionAt.exists_localDecrease_lineSearchObjective
    {f : E → ℝ} {x d : E} (h : IsDescentDirectionAt f x d) :
    ∃ δ > 0, ∀ α : ℝ, 0 < α → α < δ →
      LineSearch.profile f x d α < LineSearch.profile f x d 0 := by
  rcases h.exists_localDecrease with ⟨δ, hδ, hDecrease⟩
  refine ⟨δ, hδ, ?_⟩
  intro α hα hαδ
  rw [LineSearch.profile_zero, LineSearch.profile_apply]
  exact hDecrease α hα hαδ

/-- A descent direction at `x` is characterized by differentiability of the objective at `x`
and a strictly negative gradient pairing. The pairing already forces differentiability
because the gradient is zero at a point of nondifferentiability. -/
theorem isDescentDirectionAt_iff_differentiableAt_and_inner_gradient_neg
    (f : E → ℝ) (x d : E) :
    IsDescentDirectionAt f x d ↔
      DifferentiableAt ℝ f x ∧ inner ℝ (gradient f x) d < 0 := by
  constructor
  · intro h
    exact ⟨h.differentiableAt, h.inner_gradient_neg⟩
  · rintro ⟨_, hneg⟩
    exact hneg

end
