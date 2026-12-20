/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Order.LocalMinOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Local minimizers in pseudometric spaces

A feasible point is a constrained local minimizer when its value is minimal
among feasible points in some positive-radius closed ball about it. Strict
local minimality requires a strict inequality at every other feasible point
in such a ball. The module also defines an isolated local minimizer by
requiring uniqueness among the feasible local minimizers in some open ball.
-/

public section

open scoped Topology

variable {X : Type*} [PseudoMetricSpace X]
variable {α : Type*} [Preorder α]

/-- On a pseudometric space, a constrained local minimum of `f` on `s` is a point `a ∈ s`
whose value is at most the value at every feasible point in some positive-radius closed ball
centered at `a`. -/
theorem isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall
    (f : X → α) (s : Set X) (a : X) :
    IsConstrainedLocalMinOn f s a ↔
      a ∈ s ∧
        ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.closedBall a δ → f a ≤ f x := by
  constructor
  · rintro ⟨ha, h⟩
    change {x | f a ≤ f x} ∈ 𝓝[s] a at h
    rcases Metric.mem_nhdsWithin_iff.mp h with ⟨δ, hδ, hδball⟩
    refine ⟨ha, δ / 2, half_pos hδ, ?_⟩
    intro x hx
    apply hδball
    refine ⟨?_, hx.1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hx.2) (half_lt_self hδ)
  · rintro ⟨ha, δ, hδ, hδclosed⟩
    refine ⟨ha, ?_⟩
    change {x | f a ≤ f x} ∈ 𝓝[s] a
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
    intro x hx
    exact hδclosed x ⟨hx.2, Metric.mem_closedBall.2 (le_of_lt hx.1)⟩

/-- On a pseudometric space, a strict local minimum of `f` on `s` is a point `a ∈ s`
whose value is strictly below the value at every distinct feasible point in some positive-radius
closed ball centered at `a`. -/
theorem isStrictLocalMinOn_iff_exists_forall_mem_closedBall
    (f : X → α) (s : Set X) (a : X) :
    IsStrictLocalMinOn f s a ↔
      a ∈ s ∧
        ∃ δ > 0,
          ∀ x : X, x ∈ s ∩ Metric.closedBall a δ → x ≠ a → f a < f x := by
  constructor
  · intro h
    refine ⟨h.mem, ?_⟩
    have hlt := h.eventually_lt
    change {x | f a < f x} ∈ 𝓝[s \ {a}] a at hlt
    rcases Metric.mem_nhdsWithin_iff.mp hlt with ⟨δ, hδ, hδball⟩
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    intro x hx hxa
    apply hδball
    refine ⟨?_, hx.1, by simpa using hxa⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hx.2) (half_lt_self hδ)
  · rintro ⟨ha, δ, hδ, hδclosed⟩
    refine ⟨ha, ?_⟩
    change {x | f a < f x} ∈ 𝓝[s \ {a}] a
    refine Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, ?_⟩
    intro x hx
    exact hδclosed x ⟨hx.2.1, Metric.mem_closedBall.2 (le_of_lt hx.1)⟩
      (by simpa using hx.2.2)

/-- An isolated local minimizer `xStar` of `f` on `s` is a feasible local minimizer
such that every feasible local minimizer of `f` on `s` in some positive-radius open ball
centered at `xStar` equals `xStar`. -/
@[expose] def IsIsolatedLocalMinOn (f : X → α) (s : Set X) (xStar : X) : Prop :=
  IsConstrainedLocalMinOn f s xStar ∧
    ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.ball xStar δ → IsLocalMinOn f s x → x = xStar

/-- Isolated local minimality on `s` is equivalent to constrained local minimality
and uniqueness among feasible local minimizers in some positive-radius open ball. -/
theorem isIsolatedLocalMinOn_iff
    (f : X → α) (s : Set X) (xStar : X) :
    IsIsolatedLocalMinOn f s xStar ↔
      IsConstrainedLocalMinOn f s xStar ∧
        ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.ball xStar δ → IsLocalMinOn f s x → x = xStar :=
  Iff.rfl

/-- An isolated local minimizer on `s` is feasible. -/
theorem IsIsolatedLocalMinOn.mem
    {f : X → α} {s : Set X} {xStar : X} (h : IsIsolatedLocalMinOn f s xStar) :
    xStar ∈ s :=
  h.1.mem

/-- An isolated local minimizer on `s` is, in particular, a local minimizer on `s`. -/
theorem IsIsolatedLocalMinOn.isLocalMinOn
    {f : X → α} {s : Set X} {xStar : X} (h : IsIsolatedLocalMinOn f s xStar) :
    IsLocalMinOn f s xStar :=
  h.1.isLocalMinOn

/-- In some ball around an isolated local minimizer, every feasible local minimizer coincides
with the base point. -/
theorem IsIsolatedLocalMinOn.isolated
    {f : X → α} {s : Set X} {xStar : X} (h : IsIsolatedLocalMinOn f s xStar) :
    ∃ δ > 0, ∀ x : X, x ∈ s ∩ Metric.ball xStar δ → IsLocalMinOn f s x → x = xStar :=
  h.2
