/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang, ReasBook, Yifan Bai
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Topology.Order.StrictLocalMin
import Mathlib.Tactic.Linarith

/-!
# Local minima on open balls

The neighborhood definition of a local minimum is equivalent to minimizing
on some open norm ball about the point. For a strict local minimum the
value is strictly smaller than at every other point of the ball. The
strict characterization also applies to open balls in pseudometric spaces.
A positive quadratic lower bound near a point implies local minimality and
strict comparison on the punctured neighborhood.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

public section

open scoped Topology

section Metric

variable {X : Type*} [PseudoMetricSpace X]
variable {α : Type*} [Preorder α]

/-- A strict local minimum has strictly smaller value than every other point in some open ball. -/
theorem isStrictLocalMin_iff_exists_forall_mem_ball
    (f : X → α) (xStar : X) :
    ReasLib.IsStrictLocalMin f xStar ↔
      ∃ δ > 0, ∀ ⦃x : X⦄, x ∈ Metric.ball xStar δ → x ≠ xStar → f xStar < f x := by
  rw [ReasLib.isStrictLocalMin_iff_eventually_lt]
  constructor
  · intro h
    change {x | f xStar < f x} ∈ nhdsWithin xStar {xStar}ᶜ at h
    rcases Metric.mem_nhdsWithin_iff.mp h with ⟨δ, hδ, hδball⟩
    refine ⟨δ, hδ, fun {x} hxball hne ↦ hδball ⟨hxball, by simpa using hne⟩⟩
  · rintro ⟨δ, hδ, hδball⟩
    change {x | f xStar < f x} ∈ nhdsWithin xStar {xStar}ᶜ
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
    intro x hx
    exact hδball hx.1 (by simpa using hx.2)

end Metric

section Normed

variable {X : Type*} [SeminormedAddCommGroup X]
variable {α : Type*} [Preorder α]

/-- A local minimum minimizes the function on some open norm ball centered at the point. -/
theorem isLocalMin_iff_exists_forall_norm_sub_lt
    (f : X → α) (xStar : X) :
    IsLocalMin f xStar ↔
      ∃ δ > 0, ∀ x : X, ‖x - xStar‖ < δ → f xStar ≤ f x := by
  constructor
  · intro h
    change {x | f xStar ≤ f x} ∈ nhds xStar at h
    rcases Metric.mem_nhds_iff.mp h with ⟨δ, hδ, hδball⟩
    refine ⟨δ, hδ, fun x hx ↦ hδball ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  · rintro ⟨δ, hδ, hδnorm⟩
    change {x | f xStar ≤ f x} ∈ nhds xStar
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro x hx
    exact hδnorm x (by simpa [Metric.mem_ball, dist_eq_norm] using hx)

/-- A strict local minimum has strictly smaller value than every other point in some norm ball. -/
theorem isStrictLocalMin_iff_exists_forall_norm_sub_lt
    (f : X → α) (xStar : X) :
    ReasLib.IsStrictLocalMin f xStar ↔
      ∃ δ > 0, ∀ x : X, x ≠ xStar → ‖x - xStar‖ < δ → f xStar < f x := by
  rw [isStrictLocalMin_iff_exists_forall_mem_ball]
  constructor
  · rintro ⟨δ, hδ, hδball⟩
    refine ⟨δ, hδ, fun x hx hnorm ↦ hδball ?_ hx⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hnorm
  · rintro ⟨δ, hδ, hδnorm⟩
    refine ⟨δ, hδ, ?_⟩
    intro x hxball hx
    exact hδnorm x hx (by simpa [Metric.mem_ball, dist_eq_norm] using hxball)

end Normed

namespace ReasLib

variable {H : Type*} [NormedAddCommGroup H]

/-- A positive quadratic lower bound for `J` on a neighborhood of `fStar` makes
`fStar` a local minimizer of `J`. -/
theorem isLocalMin_of_quadratic_lower_bound
    (J : H → ℝ) (fStar : H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x) :
    IsLocalMin J fStar := by
  have hconstLe : ∀ᶠ x in 𝓝 fStar, J fStar ≤ J fStar + c * ‖x - fStar‖ ^ 2 := by
    filter_upwards with x
    -- The quadratic correction term is nonnegative.
    nlinarith [hc, sq_nonneg ‖x - fStar‖]
  have hle : ∀ᶠ x in 𝓝 fStar, J fStar ≤ J x := by
    filter_upwards [hconstLe, hbound] with x hx1 hx2
    exact hx1.trans hx2
  exact Filter.EventuallyLE.isLocalMin hle rfl
    (isLocalMin_const (a := fStar) (b := J fStar))

/-- A positive quadratic lower bound for `J` on a neighborhood of `fStar` gives
`J fStar < J x` eventually on the punctured neighborhood of `fStar`. -/
theorem eventually_lt_of_quadratic_lower_bound
    (J : H → ℝ) (fStar : H) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x) :
    ∀ᶠ x in 𝓝[≠] fStar, J fStar < J x := by
  have hbound' : ∀ᶠ x in 𝓝[≠] fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x :=
    hbound.filter_mono nhdsWithin_le_nhds
  have hne : ∀ᶠ x in 𝓝[≠] fStar, x ≠ fStar := by
    filter_upwards [eventually_mem_nhdsWithin (s := ({fStar}ᶜ : Set H))] with x hx
    simpa using hx
  filter_upwards [hbound', hne] with x hxBound hxNe
  have hxnorm : 0 < ‖x - fStar‖ := by
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxNe)
  have hxquad : 0 < c * ‖x - fStar‖ ^ 2 := by
    exact mul_pos hc (sq_pos_of_pos hxnorm)
  -- On the punctured neighborhood the positive quadratic correction is strictly positive.
  nlinarith

end ReasLib
