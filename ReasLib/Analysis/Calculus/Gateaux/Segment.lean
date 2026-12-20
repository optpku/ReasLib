/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux.LineDeriv
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr

/-!
# Mean-value estimates along segments for Gâteaux derivatives

On a convex set, a Gâteaux derivative field gives the derivative of the
restriction to a segment by applying the field to the endpoint displacement.
This formula holds within the closed parameter interval, including at its
endpoints. The one-variable mean-value inequality then bounds the function
increment by the segment length times a bound on the derivative norm.
Applying it after subtracting a fixed linear map bounds the first-order
remainder by the length times a bound on the deviation from that map.
-/

public section

open Set

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A Gâteaux derivative field on a convex set gives the derivative of the segment
pullback within the closed unit interval, including its endpoints. -/
lemma segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt
    {D : Set E} {F : E → G} {F' : E → E →L[ℝ] G}
    {x y : E}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hy : y ∈ D) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt
        (fun s ↦ F (AffineMap.lineMap x y s))
        (F' (AffineMap.lineMap x y t) (y - x))
        (Set.Icc (0 : ℝ) 1) t := by
  intro t ht
  -- Translate the line derivative at zero to the segment parameter `t`.
  let z := AffineMap.lineMap x y t
  have htranslate (s : ℝ) :
      AffineMap.lineMap x y s = z + (s - t) • (y - x) := by
    simp only [z, AffineMap.lineMap_apply_module', sub_smul]
    abel
  have hz : z ∈ D := by
    exact hD_convex.mapsTo_lineMap hx hy ht
  have hraw :
      HasDerivWithinAt
        (fun s : ℝ ↦ F (z + s • (y - x)))
        (F' z (y - x))
        ((fun s : ℝ ↦ z + s • (y - x)) ⁻¹' D)
        0 := by
    simpa [z, HasLineDerivWithinAt] using hGateaux z hz (y - x)
  have hshift :
      HasDerivWithinAt (fun s : ℝ ↦ s - t) 1 (Set.Icc (0 : ℝ) 1) t := by
    simpa using ((hasDerivAt_id t).sub_const t).hasDerivWithinAt
  have hmaps :
      MapsTo
        (fun s : ℝ ↦ s - t)
        (Set.Icc (0 : ℝ) 1)
        ((fun s : ℝ ↦ z + s • (y - x)) ⁻¹' D) := by
    intro s hs
    change z + (s - t) • (y - x) ∈ D
    rw [← htranslate s]
    exact hD_convex.mapsTo_lineMap hx hy hs
  have hcomp0 :
      HasDerivWithinAt
        ((fun s : ℝ ↦ F (z + s • (y - x))) ∘ fun s : ℝ ↦ s - t)
        ((1 : ℝ) • F' z (y - x))
        (Set.Icc (0 : ℝ) 1)
        t := by
    exact HasDerivWithinAt.scomp_of_eq t hraw hshift hmaps (by simp)
  have hcomp1 :
      HasDerivWithinAt
        (fun s : ℝ ↦ F (z + (s - t) • (y - x)))
        ((1 : ℝ) • F' z (y - x))
        (Set.Icc (0 : ℝ) 1)
        t := by
    refine hcomp0.congr ?_ ?_
    · intro s hs
      rfl
    · rfl
  have hcomp :
      HasDerivWithinAt
        (fun s : ℝ ↦ F (z + (s - t) • (y - x)))
        ((F' z) y - (F' z) x)
        (Set.Icc (0 : ℝ) 1)
        t := by
    simpa [one_smul, map_sub] using hcomp1
  have hsegment :
      HasDerivWithinAt
        (fun s ↦ F (AffineMap.lineMap x y s))
        ((F' z) y - (F' z) x)
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- Rewrite the transported function pointwise back to the affine segment parameterization.
    refine hcomp.congr ?_ ?_
    · intro s hs
      rw [htranslate s]
    · simpa [z] using
        htranslate t
  -- The affine normalization turns the transported raw line map back into the segment pullback.
  simpa [z, map_sub] using hsegment

/-- An operator norm bound `C` on the Gâteaux derivatives along a segment in a
convex set bounds the increment by `C * ‖y - x‖`. -/
theorem norm_image_sub_le_of_segment_fderiv_bound
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hx : x ∈ D)
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (x + t • (y - x))‖ ≤ C)
    (hy : y ∈ D) :
    ‖F y - F x‖ ≤ C * ‖y - x‖ := by
  -- Apply the one-variable mean-value inequality to the segment pullback of `F`.
  set g : ℝ → G := fun t ↦ F (AffineMap.lineMap x y t)
  have hderiv :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (F' (AffineMap.lineMap x y t) (y - x)) (Set.Icc (0 : ℝ) 1) t := by
    simpa [g] using
      segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt hD_convex hGateaux hx hy
  have hbound' :
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖F' (AffineMap.lineMap x y t) (y - x)‖ ≤ C * ‖y - x‖ := by
    intro t ht
    calc
      ‖F' (AffineMap.lineMap x y t) (y - x)‖ ≤ ‖F' (AffineMap.lineMap x y t)‖ * ‖y - x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y - x‖ := by
        gcongr
        simpa [AffineMap.lineMap_apply_module', add_comm] using hbound t (Set.Ico_subset_Icc_self ht)
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) hderiv hbound'
  simpa [g] using hseg

/-- An operator norm bound `C` on the deviation of the Gâteaux derivatives along
the segment from `z` to `y` from the fixed linear map `F' x` bounds the first-order
remainder by `C * ‖y - z‖`. -/
theorem norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y z : E}
    {C : ℝ}
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ w ∈ D, IsGateauxDerivativeWithinAt ℝ D F w (F' w))
    (hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F' (z + t • (y - z)) - F' x‖ ≤ C)
    (hy : y ∈ D)
    (hz : z ∈ D) :
    ‖F y - F z - F' x (y - z)‖ ≤ C * ‖y - z‖ := by
  -- Apply the segment norm bound to the shifted map `w ↦ F w - F' x w`.
  have hshifted :
      ‖(F y - F' x y) - (F z - F' x z)‖ ≤ C * ‖y - z‖ := by
    exact
      norm_image_sub_le_of_segment_fderiv_bound
        (fun w ↦ F w - F' x w)
        (fun w ↦ F' w - F' x)
        hD_convex
        (fun w hw ↦ isGateauxDerivativeWithinAt_sub_clm (A := F' x) (hGateaux w hw))
        hz
        hbound
        hy
  have hremainder :
      (F y - F' x y) - (F z - F' x z) = F y - F z - F' x (y - z) := by
    rw [map_sub]
    abel
  -- Rewrite the shifted-map difference into the usual first-order remainder.
  calc
    ‖F y - F z - F' x (y - z)‖ = ‖(F y - F' x y) - (F z - F' x z)‖ := by
      rw [hremainder]
    _ ≤ C * ‖y - z‖ := hshifted
