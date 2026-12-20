/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.SeparationOfClosures
public import ReasLib.Analysis.InnerProductSpace.HyperplaneSeparation

/-!
# Weak separation of disjoint convex sets

For two disjoint nonempty convex sets in a finite-dimensional real inner
product space, a nonzero normal orders the inner products of all pairs of
points from their respective closures. A threshold obtained from the
supremum on the first closure gives a hyperplane that weakly separates
the two closures.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sub_mem_closure_sub {S₁ S₂ : Set E} {x₁ x₂ : E}
    (hx₁ : x₁ ∈ closure S₁) (hx₂ : x₂ ∈ closure S₂) :
    x₁ - x₂ ∈ closure (S₁ - S₂) := by
  have hsub :
      (fun z : E × E ↦ z.1 - z.2) '' closure (S₁ ×ˢ S₂) ⊆ closure (S₁ - S₂) := by
    simpa [sub_image_prod] using
      (image_closure_subset_closure_image
        (continuous_fst.sub continuous_snd) :
          (fun z : E × E ↦ z.1 - z.2) '' closure (S₁ ×ˢ S₂) ⊆
            closure ((fun z : E × E ↦ z.1 - z.2) '' (S₁ ×ˢ S₂)))
  have hpair : (x₁, x₂) ∈ closure (S₁ ×ˢ S₂) := by
    simpa [closure_prod_eq] using show x₁ ∈ closure S₁ ∧ x₂ ∈ closure S₂ from ⟨hx₁, hx₂⟩
  exact hsub ⟨(x₁, x₂), hpair, rfl⟩

/-- Disjoint nonempty convex sets have ordered inner products on their respective closures. -/
theorem exists_pairwise_inner_le_on_closures
    (S₁ S₂ : Set E) (hS₁_nonempty : S₁.Nonempty) (hS₂_nonempty : S₂.Nonempty)
    (hS₁_convex : Convex ℝ S₁) (hS₂_convex : Convex ℝ S₂) (hdisj : Disjoint S₁ S₂) :
    ∃ p : E, p ≠ 0 ∧
      ∀ x₁ ∈ closure S₁, ∀ x₂ ∈ closure S₂, inner ℝ p x₁ ≤ inner ℝ p x₂ := by
  obtain ⟨p, hp, hp_sep⟩ :=
    exists_supporting_normal_of_notMem
      (S₁ - S₂) (hS₁_nonempty.sub hS₂_nonempty) (hS₁_convex.sub hS₂_convex) 0 <| by
        intro h0
        rcases h0 with ⟨x₁, hx₁, x₂, hx₂, hsub⟩
        exact Set.disjoint_left.1 hdisj hx₁ (sub_eq_zero.mp hsub ▸ hx₂)
  refine ⟨p, hp, ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have hsub : x₁ - x₂ ∈ closure (S₁ - S₂) := sub_mem_closure_sub hx₁ hx₂
  have hinner : inner ℝ p ((x₁ - x₂) - 0) ≤ (0 : ℝ) := hp_sep (x₁ - x₂) hsub
  simpa [inner_sub_right, sub_nonpos] using hinner


/-- A hyperplane weakly separates the closures of two disjoint nonempty convex sets. -/
theorem exists_separates_closures
    (S₁ S₂ : Set E) (hS₁_nonempty : S₁.Nonempty) (hS₂_nonempty : S₂.Nonempty)
    (hS₁_convex : Convex ℝ S₁) (hS₂_convex : Convex ℝ S₂) (hdisj : Disjoint S₁ S₂) :
    ∃ p : E, ∃ α : ℝ, separates (closure S₂) (closure S₁) p α := by
  obtain ⟨p, hp, hp_pairwise⟩ :=
    exists_pairwise_inner_le_on_closures S₁ S₂ hS₁_nonempty hS₂_nonempty hS₁_convex hS₂_convex
      hdisj
  rcases hS₂_nonempty.closure with ⟨x₂, hx₂⟩
  let T : Set ℝ := (fun x : E ↦ inner ℝ p x) '' closure S₁
  have hT_nonempty : T.Nonempty := by
    rcases hS₁_nonempty.closure with ⟨x₁, hx₁⟩
    exact ⟨inner ℝ p x₁, ⟨x₁, hx₁, rfl⟩⟩
  have hT_bddAbove : BddAbove T := by
    refine ⟨inner ℝ p x₂, ?_⟩
    intro y hy
    rcases hy with ⟨x₁, hx₁, rfl⟩
    exact hp_pairwise x₁ hx₁ x₂ hx₂
  refine ⟨p, sSup T, ?_⟩
  rw [separates_iff]
  refine ⟨hp, ?_, ?_⟩
  · intro x hx
    exact csSup_le hT_nonempty fun y hy ↦ by
      rcases hy with ⟨x₁, hx₁, rfl⟩
      exact hp_pairwise x₁ hx₁ x hx
  · intro x hx
    exact le_csSup hT_bddAbove ⟨x, hx, rfl⟩

end InnerProductSpace
