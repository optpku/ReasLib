/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module

public import ReasLib.Analysis.Calculus.FDeriv.Estimates
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Gradient characterizations and Taylor remainder estimates -/
public section
noncomputable section

open scoped Gradient

/-- A gradient is characterized by a closed-ball estimate for its inner-product remainder. -/
theorem hasGradientAt_iff_forall_norm_sub_le
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {f : E → 𝕜} {f' x : E} :
    HasGradientAt f f' x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : E,
      ‖x - y‖ ≤ δ → ‖f y - f x - inner 𝕜 f' (y - x)‖ ≤ ε * ‖x - y‖ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_iff_forall_norm_sub_le

/-- The canonical gradient predicate is equivalent to the affine-approximation remainder being little-o of the displacement norm. -/
theorem hasGradientAt_iff_sub_affineApproximation_isLittleO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar g : E} :
    HasGradientAt f g xBar ↔
      (fun y ↦ f y - (f xBar + inner ℝ g (y - xBar))) =o[nhds xBar] fun y ↦ ‖y - xBar‖ := by
  simpa [Asymptotics.isLittleO_norm_right, sub_eq_add_neg, add_assoc,
    add_left_comm, add_comm] using
    (hasGradientAt_iff_isLittleO : HasGradientAt f g xBar ↔
      (fun y : E ↦ f y - f xBar - inner ℝ g (y - xBar)) =o[nhds xBar] fun y ↦ y - xBar)

/-- Differentiability at a point is equivalent to existence of a gradient vector giving an affine approximation with little-o remainder. -/
theorem differentiableAt_iff_exists_sub_affineApproximation_isLittleO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar : E} :
    DifferentiableAt ℝ f xBar ↔
      ∃ g : E,
        (fun y ↦ f y - (f xBar + inner ℝ g (y - xBar))) =o[nhds xBar] fun y ↦ ‖y - xBar‖ := by
  constructor
  · intro hf
    exact ⟨∇ f xBar, hasGradientAt_iff_sub_affineApproximation_isLittleO.mp hf.hasGradientAt⟩
  · rintro ⟨g, hg⟩
    exact (hasGradientAt_iff_sub_affineApproximation_isLittleO.mpr hg).differentiableAt

/-- The translated little-o form of the first-order Taylor remainder at a differentiability point. -/
theorem gradient_taylorExpansion_isLittleO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xBar : E) (hf : DifferentiableAt ℝ f xBar) :
    (fun h ↦ f (xBar + h) - (f xBar + inner ℝ (∇ f xBar) h)) =o[nhds (0 : E)] fun h ↦ ‖h‖ := by
  rw [Asymptotics.isLittleO_norm_right]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    (hasGradientAt_iff_isLittleO_nhds_zero.mp hf.hasGradientAt)

/-- A vector satisfying the translated first-order Taylor remainder condition is the canonical gradient at the base point. -/
theorem eq_gradient_of_taylorExpansion_isLittleO
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xBar : E) (g : E)
    (hg :
      (fun h ↦ f (xBar + h) - (f xBar + inner ℝ g h)) =o[nhds (0 : E)] fun h ↦ ‖h‖) :
    g = ∇ f xBar := by
  rw [Asymptotics.isLittleO_norm_right] at hg
  have hg' :
      (fun h ↦ f (xBar + h) - f xBar - inner ℝ g h) =o[nhds (0 : E)] fun h ↦ h := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hg
  have hgrad : HasGradientAt f g xBar := by
    exact hasGradientAt_iff_isLittleO_nhds_zero.mpr hg'
  simpa using hgrad.gradient.symm

namespace ReasLib.Analysis.Calculus

open MeasureTheory
open scoped InnerProductSpace Interval

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {U : Set H} {β : NNReal} {f : H → ℝ}

private lemma hasDerivAt_comp_lineMap_gradientWithin
    (hU_open : IsOpen U) (hf : DifferentiableOn ℝ f U) {x y : H} {t : ℝ}
    (hz : AffineMap.lineMap x y t ∈ U) :
    HasDerivAt (fun s : ℝ ↦ f (AffineMap.lineMap x y s))
      (⟪gradientWithin f U (AffineMap.lineMap x y t), y - x⟫_ℝ) t := by
  let z := AffineMap.lineMap x y t
  have hfd : HasFDerivAt f (fderiv ℝ f z) z := by
    exact (hf.differentiableAt (hU_open.mem_nhds hz)).hasFDerivAt
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) ((fderiv ℝ f z) (y - x)) t := by
    exact hfd.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hinner : (fderiv ℝ f z) (y - x) = ⟪gradientWithin f U z, y - x⟫_ℝ := by
    rw [inner_gradientWithin_left, fderivWithin_of_isOpen hU_open hz]
  rw [← hinner]
  exact hcomp

private lemma gradientWithin_lineMap_continuousOn
    (hU_convex : Convex ℝ U) (hgrad : LipschitzOnWith β (gradientWithin f U) U)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) :
    ContinuousOn (fun t : ℝ ↦ gradientWithin f U (AffineMap.lineMap x y t))
      (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn (gradientWithin f U) U := hgrad.continuousOn
  refine hcont.comp AffineMap.lineMap_continuous.continuousOn ?_
  intro t ht
  exact hU_convex.lineMap_mem hx hy ht

private lemma remainder_integrand_norm_bound
    (hU_convex : Convex ℝ U) (hgrad : LipschitzOnWith β (gradientWithin f U) U)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |⟪gradientWithin f U (AffineMap.lineMap x y t) - gradientWithin f U x, y - x⟫_ℝ|
      ≤ (β : ℝ) * ‖y - x‖ ^ 2 * t := by
  have hz : AffineMap.lineMap x y t ∈ U := hU_convex.lineMap_mem hx hy ht
  have hgrad_norm :
      ‖gradientWithin f U (AffineMap.lineMap x y t) - gradientWithin f U x‖
        ≤ (β : ℝ) * ‖AffineMap.lineMap x y t - x‖ := by
    simpa only [dist_eq_norm] using hgrad.dist_le_mul (AffineMap.lineMap x y t) hz x hx
  have hline : ‖AffineMap.lineMap x y t - x‖ = t * ‖y - x‖ := by
    have hdist : dist x (AffineMap.lineMap x y t) = ‖t‖ * dist x y := dist_left_lineMap x y t
    have htnorm : ‖t‖ = t := abs_of_nonneg ht.1
    simpa only [dist_eq_norm, norm_sub_rev x, htnorm] using hdist
  calc
    |⟪gradientWithin f U (AffineMap.lineMap x y t) - gradientWithin f U x, y - x⟫_ℝ|
        ≤ ‖gradientWithin f U (AffineMap.lineMap x y t) - gradientWithin f U x‖ * ‖y - x‖ := by
          exact abs_real_inner_le_norm _ _
    _ ≤ ((β : ℝ) * ‖AffineMap.lineMap x y t - x‖) * ‖y - x‖ := by
      gcongr
    _ = ((β : ℝ) * (t * ‖y - x‖)) * ‖y - x‖ := by
      rw [hline]
    _ = (β : ℝ) * ‖y - x‖ ^ 2 * t := by
      ring

/-- For a Fréchet differentiable real-valued function on an open convex set, a
`β`-Lipschitz within-gradient bounds the absolute first-order Taylor remainder by
`(β / 2) * ‖y - x‖ ^ 2`. -/
theorem abs_gradientWithin_remainder_le
    (hU_open : IsOpen U) (hU_convex : Convex ℝ U) (hf : DifferentiableOn ℝ f U)
    (hgrad : LipschitzOnWith β (gradientWithin f U) U)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) :
    |f y - f x - ⟪y - x, gradientWithin f U x⟫_ℝ| ≤
      ((β : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradientWithin f U (AffineMap.lineMap x y t), y - x⟫_ℝ
  let ρ : ℝ → ℝ := fun t ↦
    ⟪gradientWithin f U (AffineMap.lineMap x y t) - gradientWithin f U x, y - x⟫_ℝ
  -- Differentiate `f` along the segment on the whole interval `[0,1]`.
  have hψ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t ht
    have hz : AffineMap.lineMap x y t ∈ U := by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using ht
      exact hU_convex.lineMap_mem hx hy ht'
    simpa [φ, ψ] using hasDerivAt_comp_lineMap_gradientWithin hU_open hf hz
  -- Continuity of the gradient along the segment gives interval integrability.
  have hgradCont :
      ContinuousOn (fun t : ℝ ↦ gradientWithin f U (AffineMap.lineMap x y t)) (Set.Icc (0 : ℝ) 1) :=
    gradientWithin_lineMap_continuousOn hU_convex hgrad hx hy
  have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
    exact hgradCont.inner continuousOn_const
  have hψ_int : IntervalIntegrable ψ MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one hψ_cont
  -- The fundamental theorem of calculus identifies the segment integral with `f y - f x`.
  have hFTC : ∫ t in 0..1, ψ t = f y - f x := by
    simpa [φ, ψ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hψ_int
  have hρ_eq : (fun t : ℝ ↦ ψ t - ψ 0) = ρ := by
    funext t
    simp [ψ, ρ, AffineMap.lineMap_apply_zero, inner_sub_left]
  have hconst_int : IntervalIntegrable (fun _ : ℝ ↦ ψ 0) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one continuousOn_const
  have hρ_int : IntervalIntegrable ρ MeasureTheory.volume 0 1 := by
    have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
      exact (hgradCont.sub continuousOn_const).inner continuousOn_const
    exact ContinuousOn.intervalIntegrable_of_Icc zero_le_one hρ_cont
  have hrem : f y - f x - ⟪gradientWithin f U x, y - x⟫_ℝ = ∫ t in 0..1, ρ t := by
    calc
      f y - f x - ⟪gradientWithin f U x, y - x⟫_ℝ = (∫ t in 0..1, ψ t) - ψ 0 := by
        rw [← hFTC]
        simp [ψ, AffineMap.lineMap_apply_zero]
      _ = (∫ t in 0..1, ψ t) - ∫ t in 0..1, ψ 0 := by
        simp [intervalIntegral.integral_const]
      _ = ∫ t in 0..1, (ψ t - ψ 0) := by
        rw [intervalIntegral.integral_sub hψ_int hconst_int]
      _ = ∫ t in 0..1, ρ t := by
        rw [hρ_eq]
  have hρ_abs_int : IntervalIntegrable (fun t : ℝ ↦ |ρ t|) MeasureTheory.volume 0 1 := hρ_int.abs
  have hbound_int :
      IntervalIntegrable (fun t : ℝ ↦ (β : ℝ) * ‖y - x‖ ^ 2 * t) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    continuity
  have hbound_mono :
      (∫ t in 0..1, |ρ t|) ≤ ∫ t in 0..1, (β : ℝ) * ‖y - x‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on zero_le_one hρ_abs_int hbound_int ?_
    intro t ht
    simpa [ρ] using remainder_integrand_norm_bound hU_convex hgrad hx hy ht
  calc
    |f y - f x - ⟪y - x, gradientWithin f U x⟫_ℝ|
        = |f y - f x - ⟪gradientWithin f U x, y - x⟫_ℝ| := by
          rw [real_inner_comm]
    _ = |∫ t in 0..1, ρ t| := by
      rw [hrem]
    _ ≤ ∫ t in 0..1, |ρ t| := by
      exact intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in 0..1, (β : ℝ) * ‖y - x‖ ^ 2 * t := hbound_mono
    _ = ((β : ℝ) / 2) * ‖y - x‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, _root_.integral_id]
      ring

/-- If the within-gradient is `β`-Lipschitz on `U`, its increment between two points
of `U` paired with `x - y` is bounded in absolute value by `β * ‖y - x‖ ^ 2`. -/
theorem abs_inner_sub_gradientWithin_sub_le
    (hgrad : LipschitzOnWith β (gradientWithin f U) U)
    {x y : H} (hx : x ∈ U) (hy : y ∈ U) :
    |⟪x - y, gradientWithin f U x - gradientWithin f U y⟫_ℝ| ≤
      (β : ℝ) * ‖y - x‖ ^ 2 := by
  have hgrad_norm : ‖gradientWithin f U x - gradientWithin f U y‖ ≤ (β : ℝ) * ‖x - y‖ := by
    simpa only [dist_eq_norm] using hgrad.dist_le_mul x hx y hy
  calc
    |⟪x - y, gradientWithin f U x - gradientWithin f U y⟫_ℝ|
        ≤ ‖x - y‖ * ‖gradientWithin f U x - gradientWithin f U y‖ := by
          exact abs_real_inner_le_norm _ _
    _ ≤ ‖x - y‖ * ((β : ℝ) * ‖x - y‖) := by
      gcongr
    _ = (β : ℝ) * ‖x - y‖ ^ 2 := by
      ring
    _ = (β : ℝ) * ‖y - x‖ ^ 2 := by
      rw [norm_sub_rev]
end ReasLib.Analysis.Calculus
