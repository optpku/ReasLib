/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Halfspace
public import ReasLib.Analysis.InnerProductSpace.Hyperplane
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Separation by hyperplanes

A nonzero normal and a level separate two sets when the sets lie in opposite
closed half-spaces. Proper separation requires a point off the hyperplane,
strict separation uses opposite open half-spaces, and strong separation
requires a uniform positive gap between the inner products on the two sides.

In a nontrivial proper real inner product space, disjoint closed convex sets
admit strong separation when the upper set is nonempty and bounded. If both
sets are nonempty, two strict thresholds can be placed within the gap, and
their midpoint gives a strictly separating hyperplane.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

public section

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `separates S₁ S₂ p α` means the genuine hyperplane `innerProductLevelSet p α`, with nonzero normal
`p`, leaves `S₁` in the closed upper half-space and `S₂` in the closed lower half-space
determined by `p` and `α`. -/
@[expose] def separates (S₁ S₂ : Set E) (p : E) (α : ℝ) : Prop :=
  p ≠ 0 ∧ S₁ ⊆ InnerProductSpace.upperHalfSpace p α ∧ S₂ ⊆ halfSpace p α

/-- `properlySeparates S₁ S₂ p α` means `innerProductLevelSet p α` separates `S₁` and `S₂`, and some point
of `S₁ ∪ S₂` lies off the hyperplane. -/
@[expose] def properlySeparates (S₁ S₂ : Set E) (p : E) (α : ℝ) : Prop :=
  separates S₁ S₂ p α ∧ ¬ (S₁ ∪ S₂ ⊆ innerProductLevelSet p α)

/-- `strictlySeparates S₁ S₂ p α` means the genuine hyperplane `innerProductLevelSet p α`, with nonzero
normal `p`, puts the points of `S₁` and `S₂` in opposite open half-spaces. -/
@[expose] def strictlySeparates (S₁ S₂ : Set E) (p : E) (α : ℝ) : Prop :=
  p ≠ 0 ∧ S₁ ⊆ InnerProductSpace.openUpperHalfSpace p α ∧ S₂ ⊆ openHalfSpace p α

/-- `stronglySeparates S₁ S₂ p α` means the genuine hyperplane `innerProductLevelSet p α`, with nonzero
normal `p`, admits a positive margin `ε` for which `α + ε ≤ ⟪p, x⟫` on `S₁` and
`⟪p, x⟫ ≤ α` on `S₂`. -/
@[expose] def stronglySeparates (S₁ S₂ : Set E) (p : E) (α : ℝ) : Prop :=
  p ≠ 0 ∧ ∃ ε > 0, S₁ ⊆ InnerProductSpace.upperHalfSpace p (α + ε) ∧ S₂ ⊆ halfSpace p α

/-- Separation by a fixed normal and level is equivalent to the pointwise closed-side bounds. -/
theorem separates_iff {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    separates S₁ S₂ p α ↔
      p ≠ 0 ∧ (∀ x ∈ S₁, α ≤ ⟪p, x⟫) ∧ ∀ x ∈ S₂, ⟪p, x⟫ ≤ α := by
  simp only [separates, Set.subset_def, InnerProductSpace.mem_upperHalfSpace_iff, mem_halfSpace_iff]

/-- Proper separation means that at least one point of the union lies off the separating hyperplane. -/
theorem properlySeparates_iff {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    properlySeparates S₁ S₂ p α ↔
      separates S₁ S₂ p α ∧ ∃ x ∈ S₁ ∪ S₂, ⟪p, x⟫ ≠ α := by
  classical
  simp [properlySeparates, Set.subset_def, mem_innerProductLevelSet_iff_inner_left]

/-- Proper separation is separation with the union not contained in the separating hyperplane. -/
theorem properlySeparates_iff_not_subset
    {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    properlySeparates S₁ S₂ p α ↔
      separates S₁ S₂ p α ∧ ¬ (S₁ ∪ S₂ ⊆ innerProductLevelSet p α) :=
  Iff.rfl

/-- Strict separation by a fixed normal and level is equivalent to the pointwise open-side bounds. -/
theorem strictlySeparates_iff {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    strictlySeparates S₁ S₂ p α ↔
      p ≠ 0 ∧ (∀ x ∈ S₁, α < ⟪p, x⟫) ∧ ∀ x ∈ S₂, ⟪p, x⟫ < α := by
  simp only [strictlySeparates, Set.subset_def, InnerProductSpace.mem_openUpperHalfSpace_iff,
    mem_openHalfSpace_iff_inner_left]

/-- Strong separation gives a positive margin on the upper side of the separating hyperplane. -/
theorem stronglySeparates_iff {S₁ S₂ : Set E} {p : E} {α : ℝ} :
    stronglySeparates S₁ S₂ p α ↔
      p ≠ 0 ∧ ∃ ε > 0, (∀ x ∈ S₁, α + ε ≤ ⟪p, x⟫) ∧ ∀ x ∈ S₂, ⟪p, x⟫ ≤ α := by
  simp only [stronglySeparates, Set.subset_def, InnerProductSpace.mem_upperHalfSpace_iff,
    mem_halfSpace_iff]

/-- In a nontrivial proper real inner-product space, disjoint closed convex sets `S₁` and `S₂`
admit strong separation if `S₂` is nonempty and bounded. There exist a nonzero normal `p`, a
level `α`, and a uniform margin `ε > 0` such that `α + ε ≤ ⟪p, z⟫` for every `z ∈ S₂`
and `⟪p, x⟫ ≤ α` for every `x ∈ S₁`. The lower set `S₁` may be empty. -/
theorem exists_stronglySeparates_of_disjoint_of_bounded_right [ProperSpace E] [hE : Nontrivial E]
    (S₁ S₂ : Set E) (hS₂_nonempty : S₂.Nonempty)
    (hS₁_closed : IsClosed S₁) (hS₂_closed : IsClosed S₂)
    (hS₁_convex : Convex ℝ S₁) (hS₂_convex : Convex ℝ S₂)
    (hS₂_bounded : Bornology.IsBounded S₂) (hdisj : Disjoint S₁ S₂) :
    ∃ p : E, ∃ α : ℝ, stronglySeparates S₂ S₁ p α := by
  classical
  have hS₂_compact : IsCompact S₂ :=
    Metric.isCompact_of_isClosed_isBounded hS₂_closed hS₂_bounded
  obtain rfl | hS₁_nonempty := S₁.eq_empty_or_nonempty
  · obtain ⟨p, hp⟩ := (nontrivial_iff_exists_ne (0 : E)).mp inferInstance
    have hinner : Continuous fun x : E ↦ inner ℝ p x := by
      simpa using continuous_const.inner continuous_id
    obtain ⟨x₂, hx₂, _, hx₂_min⟩ :=
      hS₂_compact.exists_sInf_image_eq_and_le hS₂_nonempty hinner.continuousOn
    refine ⟨p, inner ℝ p x₂ - 1, ?_⟩
    rw [stronglySeparates_iff]
    refine ⟨hp, 1, by norm_num, ?_, ?_⟩
    · intro x hx
      have hx₂x : inner ℝ p x₂ ≤ inner ℝ p x := hx₂_min x hx
      linarith
    · simp
  · obtain ⟨f, α, β, hS₁_lt, hαβ, hS₂_gt⟩ :=
      geometric_hahn_banach_closed_compact hS₁_convex hS₁_closed hS₂_convex hS₂_compact hdisj
    let p : E := (InnerProductSpace.toDual ℝ E).symm f
    refine ⟨p, α, ?_⟩
    rw [stronglySeparates_iff]
    refine ⟨?_, β - α, sub_pos.mpr hαβ, ?_, ?_⟩
    · intro hp
      have hf0 : f = 0 := by
        simpa [p] using congrArg (InnerProductSpace.toDual ℝ E) hp
      rcases hS₁_nonempty with ⟨x₁, hx₁⟩
      rcases hS₂_nonempty with ⟨x₂, hx₂⟩
      have hα : 0 < α := by
        simpa [hf0] using hS₁_lt x₁ hx₁
      have hβ : β < 0 := by
        simpa [hf0] using hS₂_gt x₂ hx₂
      linarith
    · intro x hx
      have hx' : β < inner ℝ p x := by
        simpa [p, InnerProductSpace.toDual_symm_apply] using hS₂_gt x hx
      linarith
    · intro x hx
      have hx' : inner ℝ p x < α := by
        simpa [p, InnerProductSpace.toDual_symm_apply] using hS₁_lt x hx
      exact hx'.le

/-- In a proper real inner-product space, disjoint nonempty closed convex sets `S₁` and
`S₂` with `S₂` bounded admit a nonzero normal `p` and thresholds `α < β` such that
`⟪p, x⟫ < α` on `S₁` and `β < ⟪p, x⟫` on `S₂`. -/
theorem exists_strict_inner_gap_of_disjoint_of_bounded_right [ProperSpace E]
    (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₂_nonempty : S₂.Nonempty)
    (hS₁_closed : IsClosed S₁) (hS₂_closed : IsClosed S₂)
    (hS₁_convex : Convex ℝ S₁) (hS₂_convex : Convex ℝ S₂)
    (hS₂_bounded : Bornology.IsBounded S₂) (hdisj : Disjoint S₁ S₂) :
    ∃ p : E, p ≠ 0 ∧ ∃ α β : ℝ, α < β ∧
      (∀ x ∈ S₁, inner ℝ p x < α) ∧ ∀ x ∈ S₂, β < inner ℝ p x := by
  have hPoint : Nontrivial E := by
    rcases hS₁_nonempty with ⟨x₁, hx₁⟩
    rcases hS₂_nonempty with ⟨x₂, hx₂⟩
    refine nontrivial_iff.2 ⟨x₁, x₂, ?_⟩
    intro h
    exact Set.disjoint_left.1 hdisj hx₁ (h ▸ hx₂)
  obtain ⟨p, a, hp⟩ :=
    exists_stronglySeparates_of_disjoint_of_bounded_right (hE := hPoint) S₁ S₂ hS₂_nonempty
      hS₁_closed hS₂_closed hS₁_convex hS₂_convex hS₂_bounded hdisj
  rw [stronglySeparates_iff] at hp
  rcases hp with ⟨hp, ε, hε, hS₂, hS₁⟩
  refine ⟨p, hp, a + ε / 3, a + 2 * ε / 3, ?_, ?_, ?_⟩
  · linarith
  · intro x hx
    have hx' := hS₁ x hx
    linarith
  · intro x hx
    have hx' := hS₂ x hx
    linarith

/-- In a proper real inner-product space, disjoint nonempty closed convex sets `S₁` and
`S₂` with `S₂` bounded admit a nonzero normal `p` and a level `γ` with
`γ < ⟪p, x⟫` on `S₂` and `⟪p, x⟫ < γ` on `S₁`. The midpoint of two strictly
separating thresholds gives such a level. -/
theorem exists_strictlySeparates_of_disjoint_of_bounded_right [ProperSpace E]
    (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₂_nonempty : S₂.Nonempty)
    (hS₁_closed : IsClosed S₁) (hS₂_closed : IsClosed S₂)
    (hS₁_convex : Convex ℝ S₁) (hS₂_convex : Convex ℝ S₂)
    (hS₂_bounded : Bornology.IsBounded S₂) (hdisj : Disjoint S₁ S₂) :
    ∃ p : E, ∃ γ : ℝ, strictlySeparates S₂ S₁ p γ := by
  obtain ⟨p, hp, α, β, hαβ, hS₁, hS₂⟩ :=
    exists_strict_inner_gap_of_disjoint_of_bounded_right S₁ S₂ hS₁_nonempty hS₂_nonempty
      hS₁_closed hS₂_closed hS₁_convex hS₂_convex hS₂_bounded hdisj
  refine ⟨p, (α + β) / 2, ?_⟩
  rw [strictlySeparates_iff]
  refine ⟨hp, ?_, ?_⟩
  · intro x hx
    have hx' := hS₂ x hx
    linarith
  · intro x hx
    have hx' := hS₁ x hx
    linarith
