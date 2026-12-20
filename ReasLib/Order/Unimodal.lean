/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs

/-!
# Unimodal functions on ordered intervals

A function is unimodal on a closed interval when it strictly decreases up to
a turning point and strictly increases thereafter. The turning-point comparison
condition is equivalent to these two strict monotonicity conditions. On a
linearly ordered domain, comparing the values at two ordered sample points
gives a smaller closed interval on which the function is still unimodal.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Chapter 2.
-/

public section

universe u v

section

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

/-- A function `φ : α → β` is unimodal on the closed interval `Set.Icc a b` if it
has a turning point `αStar ∈ Set.Icc a b` such that `φ` is strictly decreasing on
`Set.Icc a αStar` and strictly increasing on `Set.Icc αStar b`. Such an interval
is called a unimodal interval for `φ`. -/
@[expose] def unimodalOn (φ : α → β) (a b : α) : Prop :=
  ∃ αStar ∈ Set.Icc a b,
    StrictAntiOn φ (Set.Icc a αStar) ∧
      StrictMonoOn φ (Set.Icc αStar b)

/-- A function unimodal on `Set.Icc a b` has a turning point in that interval,
with strict decrease on the closed left subinterval and strict increase on the
closed right subinterval. -/
theorem unimodalOn.exists_turningPoint {φ : α → β} {a b : α} (h : unimodalOn φ a b) :
    ∃ αStar ∈ Set.Icc a b,
      StrictAntiOn φ (Set.Icc a αStar) ∧
        StrictMonoOn φ (Set.Icc αStar b) :=
  h

/-- Unimodality on `Set.Icc a b` is equivalent to the existence of a turning
point in the interval with strict decrease on the closed left subinterval and
strict increase on the closed right subinterval. -/
theorem unimodalOn_iff {φ : α → β} {a b : α} :
    unimodalOn φ a b ↔
      ∃ αStar ∈ Set.Icc a b,
        StrictAntiOn φ (Set.Icc a αStar) ∧
          StrictMonoOn φ (Set.Icc αStar b) :=
  Iff.rfl

/-- The values of `φ` strictly decrease up to the candidate turning point `αStar`
and strictly increase from it on `Set.Icc a b`. -/
structure TurningPointOrderCondition (φ : α → β) (a b : α) (αStar : Set.Icc a b) : Prop where
  /-- Two ordered points in the interval at or below `αStar` have strictly decreasing values. -/
  left_of_lt :
    ∀ ⦃α₁ α₂ : α⦄,
      α₁ ∈ Set.Icc a b →
      α₂ ∈ Set.Icc a b →
      α₁ < α₂ →
      α₂ ≤ αStar →
      φ α₁ > φ α₂
  /-- Two ordered points in the interval at or above `αStar` have strictly increasing values. -/
  right_of_lt :
    ∀ ⦃α₁ α₂ : α⦄,
      α₁ ∈ Set.Icc a b →
      α₂ ∈ Set.Icc a b →
      α₁ < α₂ →
      αStar ≤ α₁ →
      φ α₁ < φ α₂

namespace TurningPointOrderCondition

/-- The turning-point comparison condition makes `φ` strictly antitone on `Set.Icc a αStar`. -/
theorem strictAntiOn {φ : α → β} {a b : α} {αStar : Set.Icc a b}
    (h : TurningPointOrderCondition φ a b αStar) :
    StrictAntiOn φ (Set.Icc a αStar) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  exact h.left_of_lt
    ⟨hα₁.1, le_trans hα₁.2 αStar.2.2⟩
    ⟨hα₂.1, le_trans hα₂.2 αStar.2.2⟩
    hlt
    hα₂.2

/-- The turning-point comparison condition makes `φ` strictly monotone on `Set.Icc αStar b`. -/
theorem strictMonoOn {φ : α → β} {a b : α} {αStar : Set.Icc a b}
    (h : TurningPointOrderCondition φ a b αStar) :
    StrictMonoOn φ (Set.Icc αStar b) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  exact h.right_of_lt
    ⟨le_trans αStar.2.1 hα₁.1, hα₁.2⟩
    ⟨le_trans αStar.2.1 hα₂.1, hα₂.2⟩
    hlt
    hα₁.1

/-- Strict antitonicity and strict monotonicity on the closed left and right sides
give the comparison condition at `αStar`. -/
def ofStrictSides {φ : α → β} {a b : α} {αStar : Set.Icc a b}
    (hLeft : StrictAntiOn φ (Set.Icc a αStar)) (hRight : StrictMonoOn φ (Set.Icc αStar b)) :
    TurningPointOrderCondition φ a b αStar where
  left_of_lt := by
    intro α₁ α₂ hα₁ hα₂ hlt hle
    exact hLeft ⟨hα₁.1, le_trans (le_of_lt hlt) hle⟩ ⟨hα₂.1, hle⟩ hlt
  right_of_lt := by
    intro α₁ α₂ hα₁ hα₂ hlt hle
    exact hRight ⟨hle, hα₁.2⟩ ⟨le_trans hle (le_of_lt hlt), hα₂.2⟩ hlt

/-- The comparison condition at `αStar` is equivalent to strict antitonicity
on `Set.Icc a αStar` and strict monotonicity on `Set.Icc αStar b`. -/
theorem iff_strictSides {φ : α → β} {a b : α} {αStar : Set.Icc a b} :
    TurningPointOrderCondition φ a b αStar ↔
      StrictAntiOn φ (Set.Icc a αStar) ∧ StrictMonoOn φ (Set.Icc αStar b) :=
  ⟨fun h => ⟨h.strictAntiOn, h.strictMonoOn⟩, fun h => ofStrictSides h.1 h.2⟩

end TurningPointOrderCondition

/-- If some candidate in `Set.Icc a b` satisfies the turning-point comparison
condition for `φ`, then `φ` is unimodal on `Set.Icc a b`. -/
theorem unimodalOn.of_exists_turningPointOrderCondition {φ : α → β} {a b : α}
    (h : ∃ αStar : Set.Icc a b, TurningPointOrderCondition φ a b αStar) :
    unimodalOn φ a b := by
  rw [unimodalOn_iff]
  rcases h with ⟨αStar, hαStar⟩
  exact ⟨αStar, αStar.2, hαStar.strictAntiOn, hαStar.strictMonoOn⟩

/-- If there is a unique candidate in `Set.Icc a b` satisfying the turning-point
comparison condition for `φ`, then `φ` is unimodal on `Set.Icc a b`. -/
theorem unimodalOn.of_existsUnique_turningPointOrderCondition {φ : α → β} {a b : α}
    (h : ∃! αStar : Set.Icc a b, TurningPointOrderCondition φ a b αStar) :
    unimodalOn φ a b :=
  unimodalOn.of_exists_turningPointOrderCondition h.exists

end

section

variable {α : Type u} {β : Type v} [LinearOrder α] [Preorder β]

/-- If `φ` is unimodal on `Set.Icc a b` and two samples `α₁ < α₂` in that interval
satisfy `φ α₁ ≤ φ α₂`, then `φ` is unimodal on `Set.Icc a α₂`. -/
theorem unimodalOn.left_of_apply_le {φ : α → β} {a b α₁ α₂ : α}
    (h : unimodalOn φ a b)
    (hα₁ : α₁ ∈ Set.Icc a b) (hα₂ : α₂ ∈ Set.Icc a b)
    (hα : α₁ < α₂) (hφ : φ α₁ ≤ φ α₂) :
    unimodalOn φ a α₂ := by
  rcases h.exists_turningPoint with ⟨αStar, hαStar, hanti, hmono⟩
  have hαStar_le_α₂ : αStar ≤ α₂ := by
    apply le_of_not_gt
    intro hα₂_lt_αStar
    exact (not_lt_of_ge hφ)
      (hanti ⟨hα₁.1, le_of_lt (lt_trans hα hα₂_lt_αStar)⟩
        ⟨hα₂.1, le_of_lt hα₂_lt_αStar⟩ hα)
  refine ⟨αStar, ⟨hαStar.1, hαStar_le_α₂⟩, hanti, ?_⟩
  intro x hx y hy hxy
  exact hmono ⟨hx.1, le_trans hx.2 hα₂.2⟩ ⟨hy.1, le_trans hy.2 hα₂.2⟩ hxy

/-- If `φ` is unimodal on `Set.Icc a b` and two samples `α₁ < α₂` in that interval
satisfy `φ α₁ ≥ φ α₂`, then `φ` is unimodal on `Set.Icc α₁ b`. -/
theorem unimodalOn.right_of_apply_ge {φ : α → β} {a b α₁ α₂ : α}
    (h : unimodalOn φ a b)
    (hα₁ : α₁ ∈ Set.Icc a b) (hα₂ : α₂ ∈ Set.Icc a b)
    (hα : α₁ < α₂) (hφ : φ α₁ ≥ φ α₂) :
    unimodalOn φ α₁ b := by
  rcases h.exists_turningPoint with ⟨αStar, hαStar, hanti, hmono⟩
  have hα₁_le_αStar : α₁ ≤ αStar := by
    apply le_of_not_gt
    intro hαStar_lt_α₁
    exact (not_lt_of_ge hφ)
      (hmono ⟨le_of_lt hαStar_lt_α₁, hα₁.2⟩
        ⟨le_of_lt (lt_trans hαStar_lt_α₁ hα), hα₂.2⟩ hα)
  refine ⟨αStar, ⟨hα₁_le_αStar, hαStar.2⟩, ?_, hmono⟩
  intro x hx y hy hxy
  exact hanti ⟨le_trans hα₁.1 hx.1, hx.2⟩ ⟨le_trans hα₁.1 hy.1, hy.2⟩ hxy

end
