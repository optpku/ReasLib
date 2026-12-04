module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.WithTopFunction

/-!
# Convexity of partial infima for functions with value +∞

For a convex feasible set in a product space, take the infimum of an objective
over the second coordinate at each fixed first coordinate. An objective with
values in `WithTop ℝ` is viewed in `EReal` so that empty and unbounded-below
fibers have their usual infinite infima. If the real part of the objective is
convex on its effective domain, the real part of the partial infimum is convex
on each convex set of first coordinates where the infimum is finite.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 3.
-/

public section

noncomputable section

universe u v

variable {X : Type u} {Y : Type v}
variable [AddCommMonoid X] [Module ℝ X]
variable [AddCommMonoid Y] [Module ℝ Y]

/-- The real part of a partial infimum is convex on each convex subset of its finite-value
domain. This permits other fibers to be empty or unbounded below. -/
theorem partialInfProjection_convexOn_of_convexWithTop
    {Q : Set (X × Y)} {φ : X × Y → WithTop ℝ} {C : Set X}
    (hQ : Convex ℝ Q) (hφ : ConvexOn ℝ (withTopEffectiveDomain φ) (withTopRealPart φ))
    (hC : Convex ℝ C)
    (hfinite : ∀ x ∈ C, partialInfProjection Q (withTopToEReal ∘ φ) x ≠ ⊤ ∧
      partialInfProjection Q (withTopToEReal ∘ φ) x ≠ ⊥) :
    ConvexOn ℝ C (extendedRealRealPart (partialInfProjection Q (withTopToEReal ∘ φ))) := by
  let Q' := Q ∩ withTopEffectiveDomain φ
  have hQ' : Convex ℝ Q' := hQ.inter hφ.1
  have hφ' : ConvexOn ℝ Q' (withTopRealPart φ) := hφ.subset Set.inter_subset_right hQ'
  have hproj :
      partialInfProjection Q (withTopToEReal ∘ φ) =
        partialInfProjection Q' (Real.toEReal ∘ withTopRealPart φ) := by
    funext x
    let S : Set EReal := (withTopToEReal ∘ φ) '' {z : X × Y | z ∈ Q ∧ z.1 = x}
    let T : Set EReal := (Real.toEReal ∘ withTopRealPart φ) '' {z : X × Y | z ∈ Q' ∧ z.1 = x}
    have hTS : T ⊆ S := by
      intro a ha
      rcases ha with ⟨z, hz, rfl⟩
      refine ⟨z, ⟨hz.1.1, hz.2⟩, ?_⟩
      exact withTopToEReal_eq_coe_withTopRealPart_of_mem_dom hz.1.2
    have hSinsert : S ⊆ insert ⊤ T := by
      intro a ha
      rcases ha with ⟨z, hz, rfl⟩
      by_cases hzdom : z ∈ withTopEffectiveDomain φ
      · right
        refine ⟨z, ⟨⟨hz.1, hzdom⟩, hz.2⟩, ?_⟩
        exact coe_withTopRealPart_toEReal hzdom
      · left
        rw [mem_withTopEffectiveDomain_iff, lt_top_iff_ne_top] at hzdom
        have hztop : φ z = ⊤ := by
          simpa using hzdom
        exact congrArg withTopToEReal hztop
    change sInf S = sInf T
    refine le_antisymm (sInf_le_sInf hTS) ?_
    simpa using (sInf_le_sInf hSinsert : sInf (insert ⊤ T) ≤ sInf S)
  rw [hproj] at hfinite ⊢
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  exact partialInfProjection_jensen_of_mem_dom hQ' hφ' (hfinite _ hx) (hfinite _ hy)
    (hfinite _ (hC hx hy ha hb hab)) ha hb hab

end
