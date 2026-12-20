/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux.Segment
public import ReasLib.Analysis.Normed.DirectionalContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp

/-!
# Integrating Gâteaux derivatives along segments

On a convex set, a linewise continuous field of continuous linear maps gives
a continuous integrand when evaluated along the segment from `x` to `y`
on the fixed displacement `y - x`. If the field is the within-set Gâteaux
derivative of `F` and the codomain is complete, the integral of this
integrand over `[0, 1]` equals `F y - F x`. The fundamental theorem of
calculus applies to the restriction of `F` to the segment.
-/

public section

open Set
open scoped Interval Topology

variable {E G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluating a linewise continuous field of continuous linear maps along a segment
in a convex set at the segment displacement gives a continuous integrand on `[0, 1]`. -/
lemma segmentIntegrandContinuousOn_of_alongLine
    {D : Set E} {F' : E → E →L[ℝ] G} {x y : E}
    (hD_convex : Convex ℝ D)
    (hhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D F' z)
    (hx : x ∈ D)
    (hy : y ∈ D) :
    ContinuousOn
      (fun t ↦ F' (x + t • (y - x)) (y - x))
      (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  let z := AffineMap.lineMap x y t
  have htranslate (s : ℝ) :
      AffineMap.lineMap x y s = z + (s - t) • (y - x) := by
    simp only [z, AffineMap.lineMap_apply_module', sub_smul]
    abel
  have hz : z ∈ D := hD_convex.mapsTo_lineMap hx hy ht
  rcases hhemi z hz with ⟨_, hzline⟩
  have hshift :
      ContinuousWithinAt (fun s : ℝ ↦ s - t) (Set.Icc (0 : ℝ) 1) t := by
    fun_prop
  have hmaps :
      MapsTo
        (fun s : ℝ ↦ s - t)
        (Set.Icc (0 : ℝ) 1)
        {s : ℝ | z + s • (y - x) ∈ D} := by
    intro s hs
    change z + (s - t) • (y - x) ∈ D
    rw [← htranslate s]
    exact hD_convex.mapsTo_lineMap hx hy hs
  have hshiftedSegment :
      ContinuousWithinAt
        (fun s : ℝ ↦ F' (z + (s - t) • (y - x)))
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- Shift the linewise continuity test from parameter `0` at base point `z` to parameter `t` on the segment.
    have hcomp :
        ContinuousWithinAt
          (((fun u : ℝ ↦ F' (z + u • (y - x))) ∘ fun s : ℝ ↦ s - t))
          (Set.Icc (0 : ℝ) 1)
          t := by
      exact (hzline (y - x)).comp_of_eq hshift hmaps (by simp)
    have hcomp' :
        ContinuousWithinAt
          (fun s : ℝ ↦ F' (z + (s - t) • (y - x)))
          (Set.Icc (0 : ℝ) 1)
          t := by
      exact hcomp.congr (fun s hs ↦ rfl) rfl
    exact hcomp'
  have hzsegment :
      ContinuousWithinAt
        (fun s : ℝ ↦ F' (AffineMap.lineMap x y s))
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- Rewrite the shifted parameterization back to the affine segment spelling.
    exact hshiftedSegment.congr
      (fun s hs ↦ by
        rw [htranslate s])
      (by
        simpa [z] using
          htranslate t)
  have hconst :
      ContinuousWithinAt (fun _ : ℝ ↦ y - x) (Set.Icc (0 : ℝ) 1) t := by
    fun_prop
  -- Evaluate the continuous linear maps at the fixed vector `y - x`.
  simpa [z, AffineMap.lineMap_apply_module', add_comm] using hzsegment.clm_apply hconst

/-- When the codomain is complete and the Gâteaux derivative field is linewise
continuous within a convex set, the increment along a segment is the integral
of the evaluated derivative from parameter zero to one. -/
theorem segmentIntegral_eq_sub
    {D : Set E} (F : E → G) (F' : E → E →L[ℝ] G)
    {x y : E}
    [CompleteSpace G]
    (hD_convex : Convex ℝ D)
    (hGateaux : ∀ z ∈ D, IsGateauxDerivativeWithinAt ℝ D F z (F' z))
    (hhemi : ∀ z ∈ D, AlongLineWithinAt ContinuousWithinAt D F' z)
    (hx : x ∈ D)
    (hy : y ∈ D) :
    F y - F x = ∫ t in 0..1, F' (x + t • (y - x)) (y - x) := by
  set g : ℝ → G := fun t ↦ F (AffineMap.lineMap x y t)
  have hderivWithin :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt g (F' (AffineMap.lineMap x y t) (y - x)) (Set.Icc (0 : ℝ) 1) t := by
    -- Pull the Gateaux derivative back to the affine segment parameter.
    simpa [g] using
      segmentHasDerivWithinAt_of_isGateauxDerivativeWithinAt hD_convex hGateaux hx hy
  have hcont :
      ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- The segment pullback is continuous because it has a derivative within the interval.
    exact (hderivWithin t ht).continuousWithinAt
  have hderiv :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (F' (AffineMap.lineMap x y t) (y - x)) t := by
    intro t ht
    -- Interior points of `[0, 1]` upgrade a within-derivative to an ordinary derivative.
    exact (hderivWithin t (Set.mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint :
      IntervalIntegrable
        (fun t ↦ F' (AffineMap.lineMap x y t) (y - x))
        MeasureTheory.volume
        0
        1 := by
    -- The derivative profile is continuous on the whole segment, hence interval integrable.
    exact
      (by
        simpa [AffineMap.lineMap_apply_module', add_comm] using
          (segmentIntegrandContinuousOn_of_alongLine
            (F' := F') hD_convex hhemi hx hy).intervalIntegrable_of_Icc zero_le_one)
  have hFTC :
      ∫ t in 0..1, F' (AffineMap.lineMap x y t) (y - x) = g 1 - g 0 := by
    -- Apply the one-dimensional fundamental theorem of calculus to the segment pullback.
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  -- Rewrite the segment endpoints and switch back to the source spelling `x + t • (y - x)`.
  calc
    F y - F x = g 1 - g 0 := by
      simp [g, AffineMap.lineMap_apply_module', add_comm]
    _ = ∫ t in 0..1, F' (AffineMap.lineMap x y t) (y - x) := by
      symm
      exact hFTC
    _ = ∫ t in 0..1, F' (x + t • (y - x)) (y - x) := by
      simp [AffineMap.lineMap_apply_module', add_comm]
