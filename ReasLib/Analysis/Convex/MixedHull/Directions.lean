/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MixedHull
import Mathlib.Tactic

/-!
# Direction generators of mixed convex hulls

The mixed convex hull combines a set of points with a set of directions.
Enlarging the direction set by nonnegative multiples of its members
preserves the hull. Every generating direction belongs to the ray
recession cone of the hull.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise Topology

/-- Replace direction sets by positive-multiple representatives. -/
lemma mixedConvexHull_eq_of_direction_smul_cover
    {n : ℕ} {S₀ S₁ S₁' : Set (Fin n → ℝ)}
    (hS₁ : S₁ ⊆ S₁')
    (hpos :
      ∀ d ∈ S₁', ∃ d0 ∈ S₁, ∃ t : ℝ, 0 ≤ t ∧ d = t • d0) :
    mixedConvexHull (n := n) S₀ S₁' = mixedConvexHull (n := n) S₀ S₁ := by
  have hraynonneg : rayNonneg n S₁' = rayNonneg n S₁ := by
    apply Set.Subset.antisymm
    · intro x hx
      rcases hx with ⟨d, hdS₁', t, ht, rfl⟩
      rcases hpos d hdS₁' with ⟨d0, hd0S₁, t0, ht0, rfl⟩
      refine ⟨d0, hd0S₁, t * t0, ?_, ?_⟩
      · exact mul_nonneg ht (ht0)
      · simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
    · intro x hx
      rcases hx with ⟨d, hdS₁, t, ht, rfl⟩
      exact ⟨d, hS₁ hdS₁, t, ht, rfl⟩
  have hray : ray n S₁' = ray n S₁ := by
    ext x
    constructor
    · intro hx
      have hx' : x = 0 ∨ x ∈ rayNonneg n S₁' := by
        exact Set.mem_insert_iff.mp hx
      cases hx' with
      | inl hx0 =>
          subst hx0
          exact (Set.mem_insert_iff).2 (Or.inl rfl)
      | inr hxray =>
          have hxray' : x ∈ rayNonneg n S₁ := by
            simpa [hraynonneg] using hxray
          exact (Set.mem_insert_iff).2 (Or.inr hxray')
    · intro hx
      have hx' : x = 0 ∨ x ∈ rayNonneg n S₁ := by
        exact Set.mem_insert_iff.mp hx
      cases hx' with
      | inl hx0 =>
          subst hx0
          exact (Set.mem_insert_iff).2 (Or.inl rfl)
      | inr hxray =>
          have hxray' : x ∈ rayNonneg n S₁' := by
            simpa [hraynonneg] using hxray
          exact (Set.mem_insert_iff).2 (Or.inr hxray')
  have hrepr' := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) S₀ S₁'
  have hrepr := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) S₀ S₁
  calc
    mixedConvexHull (n := n) S₀ S₁' = convexHull ℝ (S₀ + ray n S₁') := hrepr'.1
    _ = convexHull ℝ (S₀ + ray n S₁) := by simpa [hray]
    _ = mixedConvexHull (n := n) S₀ S₁ := by symm; exact hrepr.1

/-- Mixed convex hulls recede along their direction set. -/
lemma rayRecessionCone_mixedConvexHull_contains
    {n : ℕ} {S₀ S₁ : Set (Fin n → ℝ)} :
    S₁ ⊆ Set.rayRecessionCone ℝ (mixedConvexHull S₀ S₁) := by
  intro d hd x hx
  intro t ht
  have hx' :
      x ∈ ⋂₀ {C : Set (Fin n → ℝ) |
        Convex ℝ C ∧ S₀ ⊆ C ∧
          ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ s : ℝ, 0 ≤ s → x + s • d ∈ C} := by
    simpa [mixedConvexHull] using hx
  refine (Set.mem_sInter).2 ?_
  intro C hC
  have hC' :
      Convex ℝ C ∧ S₀ ⊆ C ∧
        ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ s : ℝ, 0 ≤ s → x + s • d ∈ C := by
    simpa using hC
  have hxC : x ∈ C := (Set.mem_sInter).1 hx' C hC
  exact hC'.2.2 hd hxC t ht
