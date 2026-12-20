/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import ReasLib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spherical disintegration around a point

The polar map preserves the product of surface measure and the radial power
law. Fubini gives both integrability of the ray integrals and their mean.
The inverse Jacobian version is useful for integrating line estimates.
-/

public section

open Set Metric
open scoped ENNReal

namespace MeasureTheory.Measure

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma integral_volumeIoiPow (n : ℕ) (f : ℝ → F) :
    (∫ r : Ioi (0 : ℝ), f r ∂volumeIoiPow n) = ∫ r in Ioi (0 : ℝ), r ^ n • f r := by
  rw [volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
    (by filter_upwards with r using ENNReal.ofReal_lt_top)]
  refine Eq.trans ?_ (integral_subtype_comap measurableSet_Ioi (fun r : ℝ => r ^ n • f r))
  apply integral_congr_ae
  filter_upwards with r
  rw [ENNReal.toReal_ofReal (pow_nonneg r.property.le _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

local notation "dim" => Module.finrank ℝ E

/-- Polar coordinates, including the null set at the origin in the target. -/
theorem measurePreserving_sphere_smul :
    MeasurePreserving (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => p.2.val • (p.1 : E))
      (μ.toSphere.prod (volumeIoiPow (dim - 1))) μ := by
  have h := measurePreserving_subtype_coe (μa := μ) (measurableSet_singleton (0 : E)).compl
  rw [restrict_compl_singleton] at h
  exact h.comp (MeasurePreserving.symm (homeomorphUnitSphereProd E).toMeasurableEquiv
    μ.measurePreserving_homeomorphUnitSphereProd)

theorem measurePreserving_add_sphere_smul (x : E) :
    MeasurePreserving (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => x + p.2.val • (p.1 : E))
      (μ.toSphere.prod (volumeIoiPow (dim - 1))) μ :=
  (measurePreserving_add_left μ x).comp μ.measurePreserving_sphere_smul

variable {x : E} {R : ℝ} {f : E → F}

/-- Polar integration in a ball of arbitrary center. -/
theorem integral_sphere_smul_ball (hf : IntegrableOn f (ball x R) μ) :
    Integrable (fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R, r ^ (dim - 1) • f (x + r • (ω : E))) μ.toSphere ∧
      (∫ ω : sphere (0 : E) 1, ∫ r in Ioo (0 : ℝ) R, r ^ (dim - 1) • f (x + r • (ω : E)) ∂volume ∂μ.toSphere) =
      ∫ y in ball x R, f y ∂μ := by
  obtain ⟨hi, he⟩ := (μ.measurePreserving_add_sphere_smul x).fubini
    ((integrable_indicator_iff measurableSet_ball).mpr hf)
  have h : (fun ω : sphere (0 : E) 1 => ∫ r : Ioi (0 : ℝ),
      (ball x R).indicator f (x + r.val • (ω : E)) ∂volumeIoiPow (dim - 1)) =
      fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R, r ^ (dim - 1) • f (x + r • (ω : E)) := by
    funext ω
    rw [integral_volumeIoiPow (dim - 1) (fun r => (ball x R).indicator f (x + r • (ω : E)))]
    let g := fun r : ℝ => r ^ (dim - 1) • f (x + r • (ω : E))
    have hω : ‖(ω : E)‖ = 1 := by simp
    refine Eq.trans (b := ∫ r in Ioi (0 : ℝ), (Ioo 0 R).indicator g r) ?_ ?_
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := hr
      by_cases hR : r < R <;>
        simp [indicator, mem_ball, dist_eq_norm, norm_smul, hω, Real.norm_of_nonneg hr'.le,
          hr', hR, g]
    · rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  rw [← h]
  exact ⟨hi.integral_prod_left, he.trans (integral_indicator measurableSet_ball)⟩

/-- Inverse-Jacobian weights give unweighted line integrals. -/
theorem integral_sphere_smul_ball_rpow
    (hf : IntegrableOn (fun y => ‖y - x‖ ^ (1 - (dim : ℝ)) • f y) (ball x R) μ) :
    Integrable (fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R, f (x + r • (ω : E))) μ.toSphere ∧
      (∫ ω : sphere (0 : E) 1, ∫ r in Ioo (0 : ℝ) R, f (x + r • (ω : E)) ∂volume ∂μ.toSphere) =
      ∫ y in ball x R, ‖y - x‖ ^ (1 - (dim : ℝ)) • f y ∂μ := by
  have h := μ.integral_sphere_smul_ball hf
  suffices he : (fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R,
      r ^ (dim - 1) • ‖x + r • (ω : E) - x‖ ^ (1 - (dim : ℝ)) • f (x + r • (ω : E))) =
      fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R, f (x + r • (ω : E)) by
    rwa [he] at h
  funext ω
  apply setIntegral_congr_fun measurableSet_Ioo
  rintro r ⟨hr, -⟩
  have hω : ‖(ω : E)‖ = 1 := by simp
  have hd : 1 ≤ dim := Module.finrank_pos
  dsimp only
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le, hω, mul_one, smul_smul,
    ← Real.rpow_natCast r (dim - 1), Nat.cast_sub hd, ← Real.rpow_add hr]
  simp

variable {s : Set E}

/-- A measurable domain may be cut out of a ball, without imposing any boundary condition. -/
theorem setIntegral_sphere_smul (hs : MeasurableSet s) (hsub : s ⊆ ball x R)
    (hf : IntegrableOn f s μ) :
    Integrable (fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R,
      r ^ (dim - 1) • s.indicator f (x + r • (ω : E))) μ.toSphere ∧
    (∫ ω : sphere (0 : E) 1, ∫ r in Ioo (0 : ℝ) R,
      r ^ (dim - 1) • s.indicator f (x + r • (ω : E)) ∂volume ∂μ.toSphere) = ∫ y in s, f y ∂μ := by
  have h := μ.integral_sphere_smul_ball (x := x) (R := R)
    ((integrable_indicator_iff hs).mpr hf).integrableOn
  rwa [setIntegral_indicator hs, inter_eq_right.mpr hsub] at h

/-- The unweighted ray integral of a scalar density on a measurable domain. -/
theorem setIntegral_sphere_smul_rpow (hs : MeasurableSet s) (hsub : s ⊆ ball x R)
    {g : E → ℝ} (hg : IntegrableOn (fun y => g y * ‖x - y‖ ^ (1 - (dim : ℝ))) s μ) :
    Integrable (fun ω : sphere (0 : E) 1 => ∫ r in Ioo (0 : ℝ) R,
      s.indicator g (x + r • (ω : E))) μ.toSphere ∧
    (∫ ω : sphere (0 : E) 1, ∫ r in Ioo (0 : ℝ) R,
      s.indicator g (x + r • (ω : E)) ∂volume ∂μ.toSphere) =
    ∫ y in s, g y * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ := by
  have h : (fun y => ‖y - x‖ ^ (1 - (dim : ℝ)) • s.indicator g y) =
      s.indicator (fun y => g y * ‖x - y‖ ^ (1 - (dim : ℝ))) := by
    funext y
    by_cases hy : y ∈ s <;> simp [hy, norm_sub_rev y, mul_comm]
  have he := μ.integral_sphere_smul_ball_rpow (x := x) (R := R) (f := s.indicator g)
    (by rw [h]; exact ((integrable_indicator_iff hs).mpr hg).integrableOn)
  rwa [h, setIntegral_indicator hs, inter_eq_right.mpr hsub] at he

/-- Integrate a bound along each ray. The constant is the mass of the radial power law. -/
theorem setIntegral_le_of_ray_integral {f g : E → ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ ball x R) (hR : 0 ≤ R) (hf : IntegrableOn f s μ)
    (hg : IntegrableOn (fun y => g y * ‖x - y‖ ^ (1 - (dim : ℝ))) s μ)
    (h₀ : ∀ y ∈ s, 0 ≤ f y)
    (h : ∀ (ω : sphere (0 : E) 1), ∀ r ∈ Ioo (0 : ℝ) R, s.indicator f (x + r • (ω : E)) ≤
      ∫ t in Ioo (0 : ℝ) R, s.indicator g (x + t • (ω : E))) :
    ∫ y in s, f y ∂μ ≤ R ^ dim / dim * ∫ y in s, g y * ‖x - y‖ ^ (1 - (dim : ℝ)) ∂μ := by
  obtain ⟨hfi, hfe⟩ := μ.setIntegral_sphere_smul hs hsub hf
  obtain ⟨hgi, hge⟩ := μ.setIntegral_sphere_smul_rpow hs hsub hg
  have hd : 1 ≤ dim := Module.finrank_pos
  have hpow : ∫ r in Ioo (0 : ℝ) R, r ^ (dim - 1) = R ^ dim / dim := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR, integral_pow]
    simp [Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.ne_of_gt hd]
  rw [← hfe, ← hge, ← integral_const_mul]
  refine integral_mono hfi (hgi.const_mul _) (fun ω => ?_)
  let A := ∫ t in Ioo (0 : ℝ) R, s.indicator g (x + t • (ω : E))
  change _ ≤ R ^ dim / dim * A
  rw [← hpow, ← integral_mul_const]
  refine integral_mono_of_nonneg ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_nonneg (pow_nonneg hr.1.le _) (indicator_nonneg h₀ _)
  · exact ((continuous_id.pow _).mul continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact mul_le_mul_of_nonneg_left (h ω r hr) (pow_nonneg hr.1.le _)

end MeasureTheory.Measure
