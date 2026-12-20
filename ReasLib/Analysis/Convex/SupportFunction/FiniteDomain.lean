/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Finite domains of support functions

A nonempty bounded set has finite primal support in every direction. In a real
Hilbert space, inclusion in a nonempty closed convex set follows by comparing
support functions on the finite domain of that set's support function. Thus two
closed convex sets are equal if their support functions have the same finite
domain and agree there.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

namespace SupportFunction

universe u

section Seminormed

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a nonempty bounded set `Q` in a real inner-product space, every direction belongs to the
finite domain of its extended-real primal support function. Boundedness gives a uniform upper
bound on the inner products in the defining supremum, and any point of `Q` gives a finite lower
bound. -/
theorem mem_finite_domain_support_function_primal
    (Q : Set E) (hQ_nonempty : Q.Nonempty) (hQ_bounded : Bornology.IsBounded Q) (u : E) :
    u ∈ finite_domain (support_function_primal Q) := by
  rw [mem_finite_domain_iff, support_function_primal_apply_eq_sSup]
  constructor
  · obtain ⟨R, hR⟩ := hQ_bounded.exists_norm_le
    have hsSup_le :
        sSup ((fun x ↦ (inner ℝ x u : EReal)) '' Q) ≤ ((R * ‖u‖ : ℝ) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr <|
        (real_inner_le_norm x u).trans (mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg u))
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (R * ‖u‖)) hsSup_le
  · rcases hQ_nonempty with ⟨x, hxQ⟩
    intro hbot
    have hx_le :
        (inner ℝ x u : EReal) ≤ sSup ((fun x ↦ (inner ℝ x u : EReal)) '' Q) :=
      le_sSup ⟨x, hxQ, rfl⟩
    rw [hbot] at hx_le
    exact (not_le_of_gt (EReal.bot_lt_coe _)) hx_le

/-- The finite domain of the primal support function of a nonempty bounded set in a real
inner-product space is the whole space, since the support value is finite in every direction. -/
theorem finite_domain_support_function_primal_eq_univ
    (Q : Set E) (hQ_nonempty : Q.Nonempty) (hQ_bounded : Bornology.IsBounded Q) :
    finite_domain (support_function_primal Q) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun u ↦
    mem_finite_domain_support_function_primal Q hQ_nonempty hQ_bounded u

end Seminormed

section Hilbert

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `Q₂` is a nonempty closed convex set in a real Hilbert space and the primal support
function of `Q₁` is bounded above by that of `Q₂` on the finite domain of the latter, then
`Q₁ ⊆ Q₂`. Strict separation and Riesz representation give a direction where any point
outside `Q₂` has a larger inner product than the finite support value of `Q₂`. -/
theorem subset_of_support_function_le_on_finite_domain
    (Q₁ Q₂ : Set E) (hQ₂_nonempty : Q₂.Nonempty)
    (hQ₂_closed : IsClosed Q₂) (hQ₂_convex : Convex ℝ Q₂)
    (hξ : ∀ g ∈ finite_domain (support_function_primal Q₂),
      support_function_primal Q₁ g ≤ support_function_primal Q₂ g) :
    Q₁ ⊆ Q₂ := by
  intro x hxQ₁
  by_contra hxQ₂
  obtain ⟨f, r, hQ₂_lt, hrx⟩ :=
    geometric_hahn_banach_closed_point hQ₂_convex hQ₂_closed hxQ₂
  let g : E := (InnerProductSpace.toDual ℝ E).symm f
  have hpair (y : E) : inner ℝ y g = f y := by
    rw [real_inner_comm g y]
    exact InnerProductSpace.toDual_symm_apply
  have hξQ₂_le : support_function_primal Q₂ g ≤ (r : EReal) := by
    rw [support_function_primal_apply_eq_sSup]
    refine sSup_le ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((hpair y).trans_lt (hQ₂_lt y hy)).le
  have hg_dom : g ∈ finite_domain (support_function_primal Q₂) := by
    rw [mem_finite_domain_iff]
    refine ⟨ne_top_of_le_ne_top (EReal.coe_ne_top r) hξQ₂_le, ?_⟩
    rcases hQ₂_nonempty with ⟨y, hy⟩
    have hy_le : (inner ℝ y g : EReal) ≤ support_function_primal Q₂ g := by
      rw [support_function_primal_apply_eq_sSup]
      exact le_sSup ⟨y, hy, rfl⟩
    exact (EReal.bot_lt_coe _ |>.trans_le hy_le).ne'
  have hx_le : (inner ℝ x g : EReal) ≤ support_function_primal Q₁ g := by
    rw [support_function_primal_apply_eq_sSup]
    exact le_sSup ⟨x, hxQ₁, rfl⟩
  have hr_lt : (r : EReal) < support_function_primal Q₁ g :=
    (EReal.coe_lt_coe_iff.mpr ((hpair x).symm ▸ hrx)).trans_le hx_le
  exact (not_le_of_gt hr_lt) ((hξ g hg_dom).trans hξQ₂_le)

/-- Two closed convex sets in a real Hilbert space are equal if their primal support functions
have the same finite domain and agree there. The common domain determines whether both sets
are empty, since direction zero belongs to the finite domain exactly for a nonempty set. -/
theorem eq_of_support_function_eq_on_finite_domain
    (Q₁ Q₂ : Set E) (hQ₁_closed : IsClosed Q₁) (hQ₂_closed : IsClosed Q₂)
    (hQ₁_convex : Convex ℝ Q₁) (hQ₂_convex : Convex ℝ Q₂)
    (hdom : finite_domain (support_function_primal Q₁) =
      finite_domain (support_function_primal Q₂))
    (hξ : Set.EqOn (support_function_primal Q₁) (support_function_primal Q₂)
      (finite_domain (support_function_primal Q₁))) :
    Q₁ = Q₂ := by
  have hdom_empty : finite_domain (support_function_primal (∅ : Set E)) = ∅ := by
    ext g
    rw [mem_finite_domain_iff, support_function_primal_apply_eq_sSup]
    simp
  have hzero_mem (Q : Set E) (hQ : Q.Nonempty) :
      (0 : E) ∈ finite_domain (support_function_primal Q) := by
    rw [mem_finite_domain_iff, support_function_primal_apply_eq_sSup]
    have hsupport : sSup ((fun y : E ↦ (inner ℝ y (0 : E) : EReal)) '' Q) = (0 : ℝ) := by
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨y, hy, rfl⟩
        simp only [inner_zero_right, le_refl]
      · obtain ⟨y, hy⟩ := hQ
        exact le_sSup ⟨y, hy, by simp only [inner_zero_right]⟩
    rw [hsupport]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  by_cases hQ₁_nonempty : Q₁.Nonempty
  · have hQ₂_nonempty : Q₂.Nonempty := by
      by_contra hQ₂_nonempty
      have hQ₂_empty := Set.not_nonempty_iff_eq_empty.mp hQ₂_nonempty
      have hzero := hzero_mem Q₁ hQ₁_nonempty
      rw [hdom, hQ₂_empty, hdom_empty] at hzero
      exact hzero
    apply Set.Subset.antisymm
    · exact subset_of_support_function_le_on_finite_domain Q₁ Q₂
        hQ₂_nonempty hQ₂_closed hQ₂_convex fun g hg ↦ (hξ (hdom.symm ▸ hg)).le
    · exact subset_of_support_function_le_on_finite_domain Q₂ Q₁
        hQ₁_nonempty hQ₁_closed hQ₁_convex fun _ hg ↦ (hξ hg).symm.le
  · have hQ₁_empty := Set.not_nonempty_iff_eq_empty.mp hQ₁_nonempty
    have hQ₂_empty : Q₂ = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hQ₂_nonempty
      have hzero := hzero_mem Q₂ hQ₂_nonempty
      rw [← hdom, hQ₁_empty, hdom_empty] at hzero
      exact hzero
    exact hQ₁_empty.trans hQ₂_empty.symm

end Hilbert

end SupportFunction

end
