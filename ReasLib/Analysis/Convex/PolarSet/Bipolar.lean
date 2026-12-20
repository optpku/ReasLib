/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolarSet
import ReasLib.Analysis.Convex.Separation

/-!
# The one-sided bipolar theorem

In a complete real inner product space, the one-sided bipolar of a set is
the norm closure of the convex hull of the set together with the origin.
The proof rescales a strict separating functional so that its inner products
are bounded by one on the original set.

The fixed points of bipolarization are exactly the closed convex sets
containing the origin.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 7.
-/

open scoped InnerProductSpace

namespace Set

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- If a positive threshold strictly bounds the inner products with `u` on `C` and is
strictly below the inner product with `x`, scaling `u` by the inverse threshold gives a
vector in the polar of `C` whose inner product with `x` exceeds one. -/
private lemma exists_mem_polarSet_of_inner_strict_separator {C : Set 𝓗} {x u : 𝓗} {α : ℝ}
    (hα : 0 < α) (hC : ∀ y ∈ C, ⟪u, y⟫_ℝ < α) (hx : α < ⟪u, x⟫_ℝ) :
    ∃ v ∈ Cᵒ⊙, 1 < ⟪v, x⟫_ℝ := by
  have hinv : 0 < α⁻¹ := inv_pos.mpr hα
  have hcancel : α⁻¹ * α = 1 := inv_mul_cancel₀ hα.ne'
  refine ⟨α⁻¹ • u, mem_polarSet_iff_forall_inner_left_le_one.mpr ?_, ?_⟩
  · intro y hy
    simpa only [real_inner_smul_left, hcancel] using
      (mul_lt_mul_of_pos_left (hC y hy) hinv).le
  · simpa only [real_inner_smul_left, hcancel] using mul_lt_mul_of_pos_left hx hinv

/-- The one-sided bipolar of any subset `C` of a complete real inner-product space equals
the norm closure of the convex hull of `C ∪ {0}`. -/
public theorem polarSet_polarSet_eq_closedConvexHull [CompleteSpace 𝓗] (C : Set 𝓗) :
    Cᵒ⊙ᵒ⊙ = closure (convexHull ℝ (C ∪ ({0} : Set 𝓗))) := by
  apply Subset.antisymm
  · intro x hx
    let S : Set 𝓗 := closure (convexHull ℝ (C ∪ ({0} : Set 𝓗)))
    change x ∈ S
    by_contra hxS
    have hCS : C ⊆ S := fun y hy ↦
      subset_closure (subset_convexHull ℝ (C ∪ ({0} : Set 𝓗)) (Or.inl hy))
    have h0S : (0 : 𝓗) ∈ S :=
      subset_closure (subset_convexHull ℝ (C ∪ ({0} : Set 𝓗)) (Or.inr (by simp)))
    have hS_convex : Convex ℝ S := (convex_convexHull ℝ (C ∪ ({0} : Set 𝓗))).closure
    obtain ⟨u, α, hS, hxα⟩ :=
      Convex.exists_inner_strict_separation S isClosed_closure hS_convex x hxS
    have hα : 0 < α := by simpa only [inner_zero_right] using hS 0 h0S
    obtain ⟨v, hv, hvx⟩ :=
      exists_mem_polarSet_of_inner_strict_separator hα (fun y hy ↦ hS y (hCS hy)) hxα
    exact (not_lt_of_ge (mem_polarSet_iff_forall_inner_le_one.mp hx v hv)) hvx
  · exact closure_minimal
      (convexHull_min (union_singleton_zero_subset_polarSet_polarSet C) (convex_polarSet (Cᵒ⊙)))
      (isClosed_polarSet (Cᵒ⊙))

/-- A closed convex subset of a complete real inner product space containing the origin
is equal to its one-sided bipolar. -/
public theorem polarSet_polarSet_eq_of_isClosed_of_convex_of_zero_mem [CompleteSpace 𝓗]
    (C : Set 𝓗) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_zero : (0 : 𝓗) ∈ C) :
    Cᵒ⊙ᵒ⊙ = C := by
  rw [polarSet_polarSet_eq_closedConvexHull]
  apply Subset.antisymm
  · refine closure_minimal ?_ hC_closed
    refine convexHull_min ?_ hC_convex
    rintro x (hx | hx)
    · exact hx
    · have hx0 : x = 0 := by simpa using hx
      simpa [hx0] using hC_zero
  · intro x hx
    exact subset_closure (subset_convexHull ℝ (C ∪ ({0} : Set 𝓗)) (Or.inl hx))

/-- A set equal to its one-sided bipolar is closed. -/
public theorem isClosed_of_polarSet_polarSet_eq {C : Set 𝓗} (hC : Cᵒ⊙ᵒ⊙ = C) :
    IsClosed C :=
  hC ▸ isClosed_polarSet (Cᵒ⊙)

/-- A set equal to its one-sided bipolar is convex. -/
public theorem convex_of_polarSet_polarSet_eq {C : Set 𝓗} (hC : Cᵒ⊙ᵒ⊙ = C) :
    Convex ℝ C :=
  hC ▸ convex_polarSet (Cᵒ⊙)

/-- A set equal to its one-sided bipolar contains the origin. -/
public theorem zero_mem_of_polarSet_polarSet_eq {C : Set 𝓗} (hC : Cᵒ⊙ᵒ⊙ = C) :
    (0 : 𝓗) ∈ C :=
  hC ▸ zero_mem_polarSet (Cᵒ⊙)

end Set
