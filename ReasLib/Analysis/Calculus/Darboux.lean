/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Darboux

/-!
# Darboux's theorem for ordinary real derivatives

If a real function is differentiable within a nondegenerate closed interval
and differentiable at both endpoints, its ordinary derivative attains every
value strictly between the two endpoint derivatives at an interior point.
This formulation uses the intermediate value property of the within-interval
derivative and identifies it with the ordinary derivative where needed.
-/

open Set Filter
open scoped Topology

/-- Every value strictly between the ordinary derivatives at the endpoints of a
nondegenerate closed interval is attained by the derivative at an interior point,
provided the function is differentiable within the interval and at both endpoints. -/
public theorem darboux_deriv
    {f : ℝ → ℝ} {a b y : ℝ} (h₁ : a < b)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (ha : DifferentiableAt ℝ f a) (hb : DifferentiableAt ℝ f b)
    (hy : (deriv f a < y ∧ y < deriv f b) ∨ (deriv f a > y ∧ y > deriv f b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = y := by
  classical
  have hderiv :
      ∀ x ∈ Set.Icc a b,
        HasDerivWithinAt f (derivWithin f (Set.Icc a b) x) (Set.Icc a b) x := by
    intro x hx
    exact (hdiff x hx).hasDerivWithinAt
  rcases hy with hlt | hgt
  · have hlt' :
        derivWithin f (Set.Icc a b) a < y ∧ y < derivWithin f (Set.Icc a b) b := by
      simpa [ha.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨le_rfl, h₁.le⟩),
        hb.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨h₁.le, le_rfl⟩)] using hlt
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivWithinAt_eq_of_gt_of_lt h₁.le hderiv hlt'.1 hlt'.2
    have hcIoo : c ∈ Set.Ioo a b := hc
    have hmem : Set.Icc a b ∈ 𝓝 c :=
      mem_of_superset (isOpen_Ioo.mem_nhds hcIoo) Set.Ioo_subset_Icc_self
    have hdiff_c :
        DifferentiableAt ℝ f c := hdiff.differentiableAt hmem
    have hderiv_eq : derivWithin f (Set.Icc a b) c = deriv f c := by
      have hUD :
          UniqueDiffWithinAt ℝ (Set.Icc a b) c :=
        uniqueDiffWithinAt_convex (convex_Icc a b)
          (by
            have : (Set.Ioo a b).Nonempty := by
              rcases exists_between h₁ with ⟨m, hm1, hm2⟩
              exact ⟨m, hm1, hm2⟩
            simpa [interior_Icc] using this)
          (subset_closure (Set.Ioo_subset_Icc_self hcIoo))
      simpa using hdiff_c.derivWithin hUD
    refine ⟨c, hcIoo, ?_⟩
    simpa [hderiv_eq] using hceq
  · have hgt' :
        derivWithin f (Set.Icc a b) a > y ∧ y > derivWithin f (Set.Icc a b) b := by
      simpa [ha.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨le_rfl, h₁.le⟩),
        hb.derivWithin ((uniqueDiffOn_Icc h₁) _ ⟨h₁.le, le_rfl⟩)] using hgt
    obtain ⟨c, hc, hceq⟩ :=
      exists_hasDerivWithinAt_eq_of_lt_of_gt h₁.le hderiv hgt'.1 hgt'.2
    have hcIoo : c ∈ Set.Ioo a b := hc
    have hmem : Set.Icc a b ∈ 𝓝 c :=
      mem_of_superset (isOpen_Ioo.mem_nhds hcIoo) Set.Ioo_subset_Icc_self
    have hdiff_c :
        DifferentiableAt ℝ f c := hdiff.differentiableAt hmem
    have hderiv_eq : derivWithin f (Set.Icc a b) c = deriv f c := by
      have hUD :
          UniqueDiffWithinAt ℝ (Set.Icc a b) c :=
        uniqueDiffWithinAt_convex (convex_Icc a b)
          (by
            have : (Set.Ioo a b).Nonempty := by
              rcases exists_between h₁ with ⟨m, hm1, hm2⟩
              exact ⟨m, hm1, hm2⟩
            simpa [interior_Icc] using this)
          (subset_closure (Set.Ioo_subset_Icc_self hcIoo))
      simpa using hdiff_c.derivWithin hUD
    refine ⟨c, hcIoo, ?_⟩
    simpa [hderiv_eq] using hceq

