/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch
public import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Rescaling and uniqueness of exact line-search steps

Multiplying a search direction by a positive scalar divides its exact
line-search parameter by that scalar. When the objective is strictly convex
and the direction is nonzero, the affine ray parametrization is injective
and the minimizing parameter is unique.
-/

public section

namespace LineSearch.IsExact

/-- Positive rescaling of a search direction inversely rescales its exact-search
parameter. -/
theorem smul_direction_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → ℝ) (z d : E) (a c : ℝ) (hc : 0 < c) :
    LineSearch.IsExact F z (c • d) a ↔ LineSearch.IsExact F z d (c * a) := by
  -- Rewrite both ray-minimization problems by the order isomorphism `t ↦ c * t`.
  rw [LineSearch.isExact_iff, LineSearch.isExact_iff]
  constructor
  · rintro ⟨ha, hmin⟩
    refine ⟨mul_nonneg hc.le ha, ?_⟩
    intro t ht
    have htDiv : 0 ≤ t / c := div_nonneg ht hc.le
    have hbound := hmin htDiv
    calc
      F (z + (c * a) • d) = F (z + a • (c • d)) := by
        rw [smul_smul, mul_comm]
      _ ≤ F (z + (t / c) • (c • d)) := hbound
      _ = F (z + t • d) := by
        rw [smul_smul, div_mul_cancel₀ t hc.ne']
  · rintro ⟨hca, hmin⟩
    have hcNonneg : 0 ≤ c := hc.le
    have ha : 0 ≤ a := by
      apply nonneg_of_mul_nonneg_left
      · simpa only [mul_comm] using hca
      · exact hc
    refine ⟨ha, ?_⟩
    intro t ht
    have hct : 0 ≤ c * t := mul_nonneg hcNonneg ht
    have hbound := hmin hct
    calc
      F (z + a • c • d) = F (z + (c * a) • d) := by
        rw [smul_smul, mul_comm]
      _ ≤ F (z + (c * t) • d) := hbound
      _ = F (z + t • c • d) := by
        rw [smul_smul, mul_comm]

/-- Strict convexity makes exact line-search parameters unique on a nonzero ray. -/
theorem eq_of_strictConvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} (hstrict : StrictConvexOn ℝ Set.univ F)
    {z d : E} (hd : d ≠ 0) {a b : ℝ}
    (ha : LineSearch.IsExact F z d a) (hb : LineSearch.IsExact F z d b) : a = b := by
  -- Pull strict convexity back along the injective affine parametrization of the ray.
  let f : ℝ → ℝ := F ∘ AffineMap.lineMap z (z + d)
  have hEndpointsNe : z ≠ z + d := by
    intro hzd
    apply hd
    calc
      d = (z + d) - z := (add_sub_cancel_left z d).symm
      _ = z - z := by rw [← hzd]
      _ = 0 := sub_self z
  have hLineInjective :
      Function.Injective (AffineMap.lineMap (k := ℝ) z (z + d)) := by
    exact AffineMap.lineMap_injective (V1 := E) (P1 := E) ℝ hEndpointsNe
  have hfStrict : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro r _ t _ hrt c e hc he hce
    have hImageNe : AffineMap.lineMap z (z + d) r ≠
        AffineMap.lineMap z (z + d) t := hLineInjective.ne hrt
    have h := hstrict.2 (Set.mem_univ _) (Set.mem_univ _) hImageNe hc he hce
    simpa only [f, Function.comp_apply, Convex.combo_affine_apply hce] using h
  have hLine (t : ℝ) : AffineMap.lineMap z (z + d) t = z + t • d := by
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  have hfLine : f = fun t : ℝ ↦ F (z + t • d) := by
    funext t
    exact congrArg F (hLine t)
  have haData := (LineSearch.isExact_iff F z d a).mp ha
  have hbData := (LineSearch.isExact_iff F z d b).mp hb
  have haMin : IsMinOn f (Set.Ici 0) a := by
    rw [hfLine]
    exact haData.2
  have hbMin : IsMinOn f (Set.Ici 0) b := by
    rw [hfLine]
    exact hbData.2
  have hfRay : StrictConvexOn ℝ (Set.Ici 0) f := by
    refine ⟨convex_Ici 0, ?_⟩
    intro r _ t _ hrt c e hc he hce
    exact hfStrict.2 (Set.mem_univ _) (Set.mem_univ _) hrt hc he hce
  exact hfRay.eq_of_isMinOn haMin hbMin haData.1 hbData.1

end LineSearch.IsExact
