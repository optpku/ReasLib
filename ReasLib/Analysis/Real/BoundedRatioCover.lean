/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Compactness.FiberCover
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite covers for bounded ratios

On a compact set, the map `(x, t) ↦ (base x, scale x * t)` sends ratios
in `[-cutoff, cutoff]` onto the values satisfying
`|value| ≤ cutoff * scale x` for nonnegative scales. At a zero scale,
the inequality forces the value to be zero and the ratio can be chosen as zero.

An open cover of the fiber over `(center, 0)` has a finite subfamily
that covers the bounded-ratio points over a neighborhood of this target.
When the patches are covered by chart images, the postcomposed chart images
cover the corresponding nearby values.
-/

public section

/-- The bounded-ratio substitution covers the weak
inequality on a closed interval, including over a vanishing scale. -/
private lemma exists_bounded_ratio_preimage {scale cutoff value : ℝ}
    (hScale : 0 ≤ scale) (hCutoff : 0 ≤ cutoff) (hValue : |value| ≤ cutoff * scale) :
    ∃ ratio ∈ Set.Icc (-cutoff) cutoff, scale * ratio = value := by
  rcases hScale.eq_or_lt with hZero | hPos
  · -- Over the zero scale, the weak inequality forces the value to vanish.
    have hAbs : |value| ≤ 0 := by simpa only [← hZero, mul_zero] using hValue
    have hValueZero : value = 0 := abs_nonpos_iff.mp hAbs
    exact ⟨0, ⟨neg_nonpos.mpr hCutoff, hCutoff⟩, (mul_zero scale).trans hValueZero.symm⟩
  · -- On positive scales, divide only to select the preimage, not to factor the function.
    have hAbs : |value / scale| ≤ cutoff := by
      rw [abs_div, abs_of_pos hPos, div_le_iff₀ hPos]
      exact hValue
    exact ⟨value / scale, abs_le.mp hAbs, mul_div_cancel₀ value hPos.ne'⟩

/-- Open chart patches covering the central fiber of a
bounded-ratio modification give finite coverage of the nearby bounded branch. -/
lemma exists_bounded_ratio_cover_of_fiber {X Y J : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {base : X → Y} (hBase : ContinuousOn base K)
    {scale : X → ℝ} (hScale : ContinuousOn scale K) (hNonneg : ∀ x ∈ K, 0 ≤ scale x)
    {center : Y} {cutoff : ℝ} (hCutoff : 0 ≤ cutoff) {patch : J → Set (X × ℝ)}
    (hOpen : ∀ j, IsOpen (patch j))
    (hFiber : ∀ x ∈ K, base x = center → ∀ ratio ∈ Set.Icc (-cutoff) cutoff,
      scale x * ratio = 0 → ∃ j, (x, ratio) ∈ patch j) :
    ∃ (charts : Finset J) (V : Set (Y × ℝ)), IsOpen V ∧ (center, 0) ∈ V ∧
      ∀ x ∈ K, ∀ value : ℝ, (base x, value) ∈ V → |value| ≤ cutoff * scale x →
        ∃ j ∈ charts, ∃ ratio ∈ Set.Icc (-cutoff) cutoff,
          (x, ratio) ∈ patch j ∧ scale x * ratio = value := by
  let lift (point : X × ℝ) := (base point.1, scale point.1 * point.2)
  -- The whole closed ratio interval is included before taking a finite subcover.
  have hFst : Set.MapsTo Prod.fst (K ×ˢ Set.Icc (-cutoff) cutoff) K := fun _ hx ↦ hx.1
  have hScaleFst : ContinuousOn (fun point : X × ℝ ↦ scale point.1)
      (K ×ˢ Set.Icc (-cutoff) cutoff) :=
    hScale.comp continuous_fst.continuousOn hFst
  have hSnd : ContinuousOn (Prod.snd : X × ℝ → ℝ)
      (K ×ˢ Set.Icc (-cutoff) cutoff) := continuous_snd.continuousOn
  have hLift : ContinuousOn lift (K ×ˢ Set.Icc (-cutoff) cutoff) :=
    (hBase.comp continuous_fst.continuousOn hFst).prodMk (ContinuousOn.mul hScaleFst hSnd)
  obtain ⟨charts, V, hV, hCenter, hCover⟩ := IsCompact.exists_finset_cover_near_fiber
    (hK.prod isCompact_Icc) hLift (a := (center, 0)) hOpen
    (fun point hp he ↦ hFiber point.1 hp.1 (congrArg Prod.fst he) point.2 hp.2
      (congrArg Prod.snd he))
  refine ⟨charts, V, hV, hCenter, fun x hx value hNear hValue ↦ ?_⟩
  obtain ⟨ratio, hRatio, hEq⟩ := exists_bounded_ratio_preimage (hNonneg x hx) hCutoff hValue
  have hImage : lift (x, ratio) = (base x, value) := congrArg (Prod.mk (base x)) hEq
  obtain ⟨j, hj, hPatch⟩ := hCover (x, ratio) ⟨hx, hRatio⟩ (hImage.symm ▸ hNear)
  exact ⟨j, hj, ratio, hRatio, hPatch, hEq⟩

/-- If the image of each ratio chart covers its open
patch relative to the compact ratio enclosure, the charts postcomposed with
the modification cover the nearby bounded branch. -/
lemma exists_bounded_ratio_image_cover_of_fiber {X Y J P : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {base : X → Y} (hBase : ContinuousOn base K)
    {scale : X → ℝ} (hScale : ContinuousOn scale K) (hNonneg : ∀ x ∈ K, 0 ≤ scale x)
    {center : Y} {cutoff : ℝ} (hCutoff : 0 ≤ cutoff) {patch : J → Set (X × ℝ)}
    (hOpen : ∀ j, IsOpen (patch j))
    (hFiber : ∀ x ∈ K, base x = center → ∀ ratio ∈ Set.Icc (-cutoff) cutoff,
      scale x * ratio = 0 → ∃ j, (x, ratio) ∈ patch j)
    {chart : J → P → X × ℝ} {domain : J → Set P}
    (hPatch : ∀ j, (K ×ˢ Set.Icc (-cutoff) cutoff) ∩ patch j ⊆ chart j '' domain j) :
    ∃ (charts : Finset J) (V : Set (Y × ℝ)), IsOpen V ∧ (center, 0) ∈ V ∧
      ∀ x ∈ K, ∀ value : ℝ, (base x, value) ∈ V → |value| ≤ cutoff * scale x →
        ∃ j ∈ charts, (base x, value) ∈
          ((fun point : X × ℝ ↦ (base point.1, scale point.1 * point.2)) ∘ chart j) '' domain j := by
  -- First cover the bounded branch in the modification's parameter space.
  obtain ⟨charts, V, hV, hCenter, hCover⟩ :=
    exists_bounded_ratio_cover_of_fiber hK hBase hScale hNonneg hCutoff hOpen hFiber
  refine ⟨charts, V, hV, hCenter, fun x hx value hNear hValue ↦ ?_⟩
  obtain ⟨j, hj, ratio, hRatio, hMember, hValueEq⟩ := hCover x hx value hNear hValue
  -- A chart preimage of the ratio point gives the desired postcomposed preimage.
  obtain ⟨param, hParam, hChart⟩ := hPatch j ⟨⟨hx, hRatio⟩, hMember⟩
  let modify (point : X × ℝ) := (base point.1, scale point.1 * point.2)
  exact ⟨j, hj, param, hParam, (congrArg modify hChart).trans (congrArg (Prod.mk (base x)) hValueEq)⟩
