/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Tactic.Linarith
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

section

universe v

variable {E₂ : Type v} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]

/-- Along a feasible segment, the corrected first-order remainder has
derivative given by the gradient increment paired with the segment direction. -/
private lemma segment_corrected_within_remainder_hasDerivWithinAt
    {Q₂ : Set E₂} {φ : E₂ → ℝ} (hQ₂_convex : Convex ℝ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    {uBase u : E₂} (huBase : uBase ∈ Q₂) (hu : u ∈ Q₂)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun s : ℝ ↦
        φ (AffineMap.lineMap uBase u s) - φ uBase -
          s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
      (inner ℝ
        (gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) -
          gradientWithin φ Q₂ uBase)
        (u - uBase))
      (Set.Icc (0 : ℝ) 1)
      t := by
  let seg : ℝ → E₂ := AffineMap.lineMap uBase u
  have hseg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) Q₂ := hQ₂_convex.mapsTo_lineMap huBase hu
  have hseg_mem : seg t ∈ Q₂ := hseg_maps ht
  have hseg_deriv :
      HasDerivWithinAt
        (fun s : ℝ ↦ φ (seg s))
        (inner ℝ (gradientWithin φ Q₂ (seg t)) (u - uBase))
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- Differentiate `φ` along the feasible chord from `uBase` to `u`.
    simpa only [seg, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hφ_hasGradientWithinAt hseg_mem).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq t
        AffineMap.hasDerivWithinAt_lineMap hseg_maps rfl
  have hlin :
      HasDerivWithinAt
        (fun s : ℝ ↦ s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
        (inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- The affine correction contributes the fixed base gradient pairing.
    simpa [one_mul] using
      ((hasDerivAt_id t).mul_const
        (inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))).hasDerivWithinAt
  have hconst : HasDerivWithinAt (fun _ : ℝ ↦ φ uBase) 0 (Set.Icc (0 : ℝ) 1) t := by
    simpa using (hasDerivAt_const t (φ uBase)).hasDerivWithinAt
  have hmain :
      HasDerivWithinAt
        (fun s : ℝ ↦
          φ (seg s) - φ uBase -
            s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
        (inner ℝ (gradientWithin φ Q₂ (seg t)) (u - uBase) -
          inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
        (Set.Icc (0 : ℝ) 1)
        t := by
    -- Subtract the constant part first, then the linear correction.
    change HasDerivWithinAt
      (((fun s : ℝ ↦ φ (seg s)) - (fun _ : ℝ ↦ φ uBase)) -
        (fun s : ℝ ↦ s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))) _ _ _
    simpa only [sub_zero] using (hseg_deriv.sub hconst).sub hlin
  -- Rewrite the derivative as the inner product with the gradient increment.
  simpa [inner_sub_left] using hmain

/-- On the open segment, the derivative of the corrected first-order remainder
is bounded in absolute value by the Lipschitz constant times the segment parameter and the
squared chord length. -/
private lemma segment_corrected_within_remainder_deriv_abs_le
    {Q₂ : Set E₂} {φ : E₂ → ℝ} {L₂φ : NNReal} (hQ₂_convex : Convex ℝ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    (hφ_gradient_lipschitz :
      LipschitzOnWith L₂φ (fun u ↦ gradientWithin φ Q₂ u) Q₂)
    {uBase u : E₂} (huBase : uBase ∈ Q₂) (hu : u ∈ Q₂)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |deriv
        (fun s : ℝ ↦
          φ (AffineMap.lineMap uBase u s) - φ uBase -
            s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase))
        t| ≤
      (L₂φ : ℝ) * t * ‖u - uBase‖ ^ (2 : ℕ) := by
  have hderivWithin :=
    segment_corrected_within_remainder_hasDerivWithinAt
      hQ₂_convex hφ_hasGradientWithinAt huBase hu (Set.mem_Icc_of_Ioo ht)
  have hderivAt := hderivWithin.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  rw [hderivAt.deriv]
  have hseg_mem : AffineMap.lineMap uBase u t ∈ Q₂ :=
    (hQ₂_convex.mapsTo_lineMap huBase hu) (Set.mem_Icc_of_Ioo ht)
  have hgrad_bound :
      ‖gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) - gradientWithin φ Q₂ uBase‖ ≤
        (L₂φ : ℝ) * ‖AffineMap.lineMap uBase u t - uBase‖ := by
    simpa [dist_eq_norm] using hφ_gradient_lipschitz.norm_sub_le hseg_mem huBase
  have hseg_norm : ‖AffineMap.lineMap uBase u t - uBase‖ = t * ‖u - uBase‖ := by
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_pos ht.1, norm_sub_rev] using
      (dist_lineMap_left uBase u t)
  have hinner :
      |inner ℝ
          (gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) -
            gradientWithin φ Q₂ uBase)
          (u - uBase)| ≤
        ‖gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) -
            gradientWithin φ Q₂ uBase‖ * ‖u - uBase‖ := by
    simpa [real_inner_comm] using
      abs_real_inner_le_norm
        (gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) - gradientWithin φ Q₂ uBase)
        (u - uBase)
  -- Combine Cauchy-Schwarz with the feasible-set Lipschitz gradient estimate.
  calc
    |inner ℝ
        (gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) -
          gradientWithin φ Q₂ uBase)
        (u - uBase)| ≤
      ‖gradientWithin φ Q₂ (AffineMap.lineMap uBase u t) -
          gradientWithin φ Q₂ uBase‖ * ‖u - uBase‖ := hinner
    _ ≤ ((L₂φ : ℝ) * ‖AffineMap.lineMap uBase u t - uBase‖) * ‖u - uBase‖ := by
      gcongr
    _ = ((L₂φ : ℝ) * (t * ‖u - uBase‖)) * ‖u - uBase‖ := by
      rw [hseg_norm]
    _ = (L₂φ : ℝ) * t * ‖u - uBase‖ ^ (2 : ℕ) := by
      ring

/-- If the within-gradient of `φ` is valid and Lipschitz on the convex set `Q₂`,
its first-order model at a feasible base point minus half the Lipschitz constant times
the squared displacement is a lower bound for `φ` at every feasible point. -/
theorem gradientWithin_lower_quadratic_model
    {Q₂ : Set E₂} {φ : E₂ → ℝ} {L₂φ : NNReal} (hQ₂_convex : Convex ℝ Q₂)
    (hφ_hasGradientWithinAt :
      ∀ ⦃u : E₂⦄, u ∈ Q₂ →
        HasGradientWithinAt φ (gradientWithin φ Q₂ u) Q₂ u)
    (hφ_gradient_lipschitz :
      LipschitzOnWith L₂φ (fun u ↦ gradientWithin φ Q₂ u) Q₂)
    {uBase u : E₂} (huBase : uBase ∈ Q₂) (hu : u ∈ Q₂) :
    φ uBase +
        inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase) -
        ((L₂φ : ℝ) / 2) * ‖u - uBase‖ ^ (2 : ℕ) ≤
      φ u := by
  let remainder : ℝ → ℝ := fun s ↦
    φ (AffineMap.lineMap uBase u s) - φ uBase -
      s * inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase)
  have hcont : ContinuousOn remainder (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- Every point of the feasible segment has a within-set derivative for the corrected remainder.
    exact
      (segment_corrected_within_remainder_hasDerivWithinAt
        hQ₂_convex hφ_hasGradientWithinAt huBase hu ht).continuousWithinAt
  have hdiff : DifferentiableOn ℝ remainder (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    -- On the open interval, the within-derivative upgrades to an ordinary derivative.
    exact
      ((segment_corrected_within_remainder_hasDerivWithinAt
          hQ₂_convex hφ_hasGradientWithinAt huBase hu
          (Set.mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt
        |>.differentiableWithinAt
  have hbound :=
    norm_sub_le_integral_of_norm_deriv_le_of_le
      (by norm_num)
      hcont
      hdiff
      (Filter.Eventually.of_forall fun t ht_mem ↦
        segment_corrected_within_remainder_deriv_abs_le
          hQ₂_convex hφ_hasGradientWithinAt hφ_gradient_lipschitz huBase hu ht_mem)
      (by
        simpa [mul_assoc] using
          (show IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 from
            intervalIntegrable_id).const_mul ((L₂φ : ℝ) * ‖u - uBase‖ ^ (2 : ℕ)))
  have hR0 : remainder 0 = 0 := by
    simp [remainder]
  have hR1 :
      remainder 1 =
        φ u - φ uBase - inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase) := by
    simp [remainder]
  rw [hR1, hR0, sub_zero, Real.norm_eq_abs] at hbound
  have hrem :=
    abs_le.mp <|
      calc
        |φ u - φ uBase - inner ℝ (gradientWithin φ Q₂ uBase) (u - uBase)| ≤
            ∫ t in (0 : ℝ)..1, (L₂φ : ℝ) * t * ‖u - uBase‖ ^ (2 : ℕ) := hbound
        _ = ((L₂φ : ℝ) / 2) * ‖u - uBase‖ ^ (2 : ℕ) := by
            calc
              ∫ t in (0 : ℝ)..1, (L₂φ : ℝ) * t * ‖u - uBase‖ ^ (2 : ℕ) =
                  ∫ t in (0 : ℝ)..1, ((L₂φ : ℝ) * ‖u - uBase‖ ^ (2 : ℕ)) * t := by
                    congr with t
                    ring
              _ = ((L₂φ : ℝ) * ‖u - uBase‖ ^ (2 : ℕ)) * ∫ t in (0 : ℝ)..1, t := by
                    rw [intervalIntegral.integral_const_mul]
              _ = ((L₂φ : ℝ) / 2) * ‖u - uBase‖ ^ (2 : ℕ) := by
                    rw [integral_id]
                    norm_num
                    ring
  linarith [hrem.1]

end

end ReasLib.Analysis.Calculus
