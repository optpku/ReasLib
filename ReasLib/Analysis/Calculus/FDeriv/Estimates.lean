/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen, Zichen Wang
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # Closed-ball remainder estimates for Fréchet derivatives -/
@[expose] public section
open Topology

/-- A Fréchet derivative is characterized by arbitrarily small relative remainder bounds
on some closed ball. The codomain and scalar field need not be real. -/
theorem hasFDerivAt_iff_forall_norm_sub_le
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E →L[𝕜] F} {x : E} :
    HasFDerivAt f f' x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : E,
      ‖x - y‖ ≤ δ → ‖f y - f x - f' (y - x)‖ ≤ ε * ‖x - y‖ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    apply Metric.nhds_basis_closedBall.mem_iff.mpr
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound y (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)

/-- If `f` is differentiable on the closed segment from `x` to `y` and its derivative
difference from the derivative at `x` is bounded by `C * ‖z - x‖ ^ β`, with `C, β ≥ 0`,
then its first-order remainder at `y` is bounded by `C * ‖y - x‖ ^ (1 + β)`.
This mean-value estimate does not assert the sharp integral constant. -/
theorem norm_firstOrderRemainder_le_of_holderDerivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x y : E} {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hf : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖z - x‖ ^ β) :
    ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + β) := by
  have hbound (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ C * ‖y - x‖ ^ β := by
    apply (h z hz).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_of_mem_segment hz) hβ) hC
  have hmean := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    hf hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hpow : ‖y - x‖ ^ (1 + β) = ‖y - x‖ * ‖y - x‖ ^ β := by
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hβ, Real.rpow_one]
  rw [hpow]
  calc
    _ ≤ C * ‖y - x‖ ^ β * ‖y - x‖ := hmean
    _ = _ := by ring

open scoped NNReal

/-- If `g` is differentiable at every point of `s` and its Fréchet derivative is
`L`-Lipschitz on `s`, then on any segment from `x` to `y` contained in `s`, the
first-order Taylor remainder is bounded by `(L / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_sub_sub_fderiv_le_of_lipschitzOnWith
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (L : ℝ≥0) (s : Set E) (x y : E)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hL : LipschitzOnWith L (fderiv ℝ g) s)
    (hsegment : segment ℝ x y ⊆ s) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤
      (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  -- Subtract the fixed linear prediction from the restriction of `g` to the segment.
  let d : E := y - x
  let baseDerivative : F := fderiv ℝ g x d
  let path : ℝ → F := fun t ↦ g (AffineMap.lineMap x y t) - t • baseDerivative
  have hpathDeriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt path
      (fderiv ℝ g (AffineMap.lineMap x y t) d - baseDerivative) t := by
    have hlineMem : AffineMap.lineMap x y t ∈ s :=
      hsegment (lineMap_mem_segment ℝ x y ht)
    have hcomposition : HasDerivAt (g ∘ AffineMap.lineMap x y)
        (fderiv ℝ g (AffineMap.lineMap x y t) d) t := by
      simpa only [d] using
        (hg (AffineMap.lineMap x y t) hlineMem).hasFDerivAt.comp_hasDerivAt t
          AffineMap.hasDerivAt_lineMap
    have hlinear : HasDerivAt (fun u : ℝ ↦ u • baseDerivative) baseDerivative t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const baseDerivative
    have hsub := hcomposition.sub hlinear
    have hpathEq : path =ᶠ[nhds t]
        ((g ∘ AffineMap.lineMap x y) - fun u : ℝ ↦ u • baseDerivative) := by
      filter_upwards with u
      rfl
    exact hsub.congr_of_eventuallyEq hpathEq
  have hx : x ∈ s := hsegment (left_mem_segment ℝ x y)
  have hderivBound (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      ‖deriv path t‖ ≤ (L : ℝ) * (t * ‖d‖ ^ 2) := by
    have hlineMem : AffineMap.lineMap x y t ∈ s :=
      hsegment (lineMap_mem_segment ℝ x y ⟨ht.1.le, ht.2.le⟩)
    have hderivativeLip :
        ‖fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x‖ ≤
          (L : ℝ) * dist (AffineMap.lineMap x y t) x := by
      simpa only [dist_eq_norm] using
        hL.dist_le_mul (AffineMap.lineMap x y t) hlineMem x hx
    rw [(hpathDeriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    calc
      ‖fderiv ℝ g (AffineMap.lineMap x y t) d - fderiv ℝ g x d‖ ≤
          ‖fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x‖ * ‖d‖ := by
        simpa only [sub_apply] using
          (fderiv ℝ g (AffineMap.lineMap x y t) - fderiv ℝ g x).le_opNorm d
      _ ≤ ((L : ℝ) * dist (AffineMap.lineMap x y t) x) * ‖d‖ :=
        mul_le_mul_of_nonneg_right hderivativeLip (norm_nonneg d)
      _ = (L : ℝ) * (t * ‖d‖ ^ 2) := by
        rw [dist_lineMap_left]
        simp only [Real.norm_eq_abs, abs_of_pos ht.1, dist_eq_norm, d]
        rw [norm_sub_rev]
        ring
  have hpathContinuousOn : ContinuousOn path (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hpathDeriv t ht).continuousAt.continuousWithinAt
  have hpathDifferentiableOn : DifferentiableOn ℝ path (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    exact (hpathDeriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
  have hmajorantIntegrable : IntervalIntegrable
      (fun t : ℝ ↦ (L : ℝ) * (t * ‖d‖ ^ 2)) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hdisplacement :
      ‖path 1 - path 0‖ ≤ ∫ t in 0..1, (L : ℝ) * (t * ‖d‖ ^ 2) := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    · exact hpathContinuousOn
    · exact hpathDifferentiableOn
    · filter_upwards with t
      exact fun ht ↦ hderivBound t ht
    · exact hmajorantIntegrable
  have hintegralId : (∫ t : ℝ in 0..1, t) = 1 / 2 := by
    have hprimitive (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have hraw := ((hasDerivAt_id t).pow 2).div_const 2
      have hderivEq : ((2 : ℝ) * t ^ (2 - 1) * 1) / 2 = t := by
        ring
      have hderiv := hraw.congr_deriv hderivEq
      have hfunctionEq : (fun u : ℝ ↦ u ^ 2 / 2) =ᶠ[nhds t]
          (fun u : ℝ ↦ (id ^ 2) u / 2) := by
        filter_upwards with u
        rfl
      exact hderiv.congr_of_eventuallyEq hfunctionEq
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hprimitive t)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at heval ⊢
  -- The endpoints recover the Taylor remainder, and the scalar majorant integrates to `L / 2`.
  calc
    ‖g y - g x - fderiv ℝ g x (y - x)‖ = ‖path 1 - path 0‖ := by
      simp only [path, baseDerivative, d, AffineMap.lineMap_apply_one,
        AffineMap.lineMap_apply_zero, one_smul, zero_smul, sub_zero]
      congr 1
      module
    _ ≤ ∫ t in 0..1, (L : ℝ) * (t * ‖d‖ ^ 2) := hdisplacement
    _ = (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
        hintegralId]
      simp only [d]
      ring

namespace LALM

/-- A Lipschitz Fréchet derivative on the segment from `x` to `y` gives a first-order
Taylor remainder bounded by half the Lipschitz constant times `‖y - x‖ ^ 2`. -/
lemma norm_sub_sub_fderiv_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (g : E → F) (L : ℝ≥0) (s : Set E) (x y : E)
    (hg : ∀ z ∈ s, DifferentiableAt ℝ g z)
    (hL : LipschitzOnWith L (fderiv ℝ g) s)
    (hsegment : segment ℝ x y ⊆ s) :
    ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤
      (L : ℝ) / 2 * ‖y - x‖ ^ 2 :=
  norm_sub_sub_fderiv_le_of_lipschitzOnWith g L s x y hg hL hsegment

end LALM
