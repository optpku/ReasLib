/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Topology.Order.StrictLocalMin

/-!
# Local minima on open balls

The neighborhood definition of a local minimum is equivalent to minimizing
on some open norm ball about the point. For a strict local minimum the
value is strictly smaller than at every other point of the ball. The
strict characterization also applies to open balls in pseudometric spaces.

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
