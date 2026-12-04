/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.QuasiRelativeInterior
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Relative interiors of images and differences

In finite dimensions, taking the relative interior of a nonempty convex
set commutes with linear images and with Minkowski differences of
nonempty convex sets. For strong relative interiors, the origin
condition for `D - L '' C` is equivalent to the product origin condition
for `C ×ˢ D` minus the graph of `L`. A cone condition checked on generating
subsets of `C` and `D` suffices for both origin conditions.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and
  Monotone Operator Theory in Hilbert Spaces* (2017), Chapter 6.
-/

public section

open Set
open scoped Pointwise

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]

/-- For a nonempty convex set `C` in a finite-dimensional real Hilbert space, a continuous
linear map into a finite-dimensional real Hilbert space sends the relative interior of `C`
onto the relative interior of its image. -/
theorem ContinuousLinearMap.relativeInterior_image_of_finiteDimensional
    (L : H →L[ℝ] K) (C : Set H) (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C) :
    ri (L '' C) = L '' ri C := by
  have hri_nonempty : (ri C).Nonempty :=
    Convex.relativeInterior_nonempty hC_nonempty hC_convex
  have hqri_nonempty : (qri C).Nonempty := by
    rw [← Convex.relativeInterior_eq_quasiRelativeInterior hC_convex]
    exact hri_nonempty
  calc
    ri (L '' C) = L '' qri C :=
      ContinuousLinearMap.relativeInterior_image L hC_convex hqri_nonempty
    _ = L '' ri C := by
      rw [← Convex.relativeInterior_eq_quasiRelativeInterior hC_convex]

/-- For nonempty convex sets `C` and `D` in a finite-dimensional real Hilbert space, the
relative interior of the Minkowski difference `C - D` equals `ri C - ri D`. -/
theorem Convex.relativeInterior_sub
    (C D : Set H) (hC_nonempty : C.Nonempty) (hD_nonempty : D.Nonempty)
    (hC_convex : Convex ℝ C) (hD_convex : Convex ℝ D) :
    ri (C - D) = ri C - ri D := by
  -- Use the L² norm on the product to obtain an inner product space.
  let e : WithLp 2 (H × H) ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let S : Set (WithLp 2 (H × H)) := e.symm '' (C ×ˢ D : Set (H × H))
  let L : WithLp 2 (H × H) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H - ContinuousLinearMap.snd ℝ H H).comp e.toContinuousLinearMap
  have hS_nonempty : S.Nonempty := by
    -- The transported product set is nonempty because `C ×ˢ D` is.
    simpa [S] using Set.Nonempty.image e.symm (hC_nonempty.prod hD_nonempty)
  have hS_convex : Convex ℝ S := by
    -- Linear equivalences preserve convexity of the product set.
    simpa [S] using Convex.linear_image (hC_convex.prod hD_convex) e.symm.toLinearMap
  have himage_prod_sub (T U : Set H) :
      L '' (e.symm '' (T ×ˢ U : Set (H × H))) = T - U := by
    ext x
    constructor
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      rw [Set.mem_sub]
      refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
      simp [L, e]
    · intro hx
      rw [Set.mem_sub] at hx
      rcases hx with ⟨t, ht, u, hu, rfl⟩
      refine ⟨e.symm (t, u), ?_, ?_⟩
      · exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
      · simp [L, e]
  have hriS : ri S = e.symm '' (ri C ×ˢ ri D : Set (H × H)) := by
    -- Transport the product intrinsic interior across the `WithLp` affine equivalence and then
    -- rewrite the factors back to relative interiors on `H`.
    let φ := e.symm.toLinearEquiv.toAffineEquiv
    calc
      ri S = _root_.intrinsicInterior ℝ S := by
        rw [Convex.relativeInterior_eq_intrinsicInterior hS_convex]
      _ = φ '' _root_.intrinsicInterior ℝ (C ×ˢ D : Set (H × H)) :=
        φ.intrinsicInterior_image (C ×ˢ D)
      _ = φ '' (_root_.intrinsicInterior ℝ C ×ˢ _root_.intrinsicInterior ℝ D) := by
        rw [intrinsicInterior_prod_eq]
      _ = e.symm '' (ri C ×ˢ ri D : Set (H × H)) := by
        change φ '' (_root_.intrinsicInterior ℝ C ×ˢ _root_.intrinsicInterior ℝ D) =
          φ '' (ri C ×ˢ ri D)
        rw [← Convex.relativeInterior_eq_intrinsicInterior hC_convex,
          ← Convex.relativeInterior_eq_intrinsicInterior hD_convex]
  -- Apply the image formula to the subtraction map, whose image on the product is the
  -- Minkowski difference.
  calc
    ri (C - D) = ri (L '' S) := by
      rw [himage_prod_sub C D]
    _ = L '' ri S :=
      L.relativeInterior_image_of_finiteDimensional S hS_nonempty hS_convex
    _ = L '' (e.symm '' (ri C ×ˢ ri D : Set (H × H))) := by
      rw [hriS]
    _ = ri C - ri D := by
      rw [himage_prod_sub (ri C) (ri D)]
