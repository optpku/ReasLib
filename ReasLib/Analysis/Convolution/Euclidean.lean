/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-!
# Scalar convolution on Euclidean space

Pairing a convolution with a compactly supported test function transfers the kernel to
translations of the test function. Convolution also preserves compactness of support for
inputs that vanish almost everywhere off a compact set.
-/

public section

open MeasureTheory Set Filter
open scoped Convolution

variable {d : ℕ}

namespace MeasureTheory

/-- Fubini and translation of Euclidean volume move scalar convolution onto a continuous,
compactly supported test function. -/
lemma integral_convolution_mul_eq {f ρ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hρ : Integrable ρ) (hh : Continuous h)
    (hc : HasCompactSupport h) :
    (∫ x, (ρ ⋆ f) x * h x) = ∫ z, ρ z * ∫ y, f y * h (y + z) := by
  obtain ⟨C, hC⟩ := hh.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hF : Integrable (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) ↦
      (ρ p.2 * f (p.1 - p.2)) * h p.1) (volume.prod volume) :=
    (hρ.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf).mul_bdd
      (hh.comp continuous_fst).aestronglyMeasurable (.of_forall fun p ↦ hC ⟨p.1, rfl⟩)
  have hswap := integral_integral_swap
    (f := fun x z : EuclideanSpace ℝ (Fin d) ↦ (ρ z * f (x - z)) * h x) hF
  calc
    _ = ∫ x, ∫ z, (ρ z * f (x - z)) * h x := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        integral_mul_const]
    _ = ∫ z, ∫ x, (ρ z * f (x - z)) * h x := hswap
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← integral_add_right_eq_self (fun x ↦ (ρ z * f (x - z)) * h x) z]
      simp only [add_sub_cancel_right, mul_assoc, integral_const_mul]

/-- For integrable scalars `f` and `ρ` and a continuous compactly supported test function `h`,
the transposed pairing `ρ z * ∫ y, f y * h (y + z)` is integrable. -/
lemma integrable_mul_integral_mul_add {f ρ h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hρ : Integrable ρ) (hh : Continuous h)
    (hc : HasCompactSupport h) :
    Integrable (fun z ↦ ρ z * ∫ y, f y * h (y + z)) := by
  obtain ⟨C, hC⟩ := hh.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hF : Integrable (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) ↦
      (ρ p.1 * f p.2) * h (p.2 + p.1)) (volume.prod volume) :=
    (hρ.mul_prod hf).mul_bdd ((hh.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable)
      (.of_forall fun p ↦ hC ⟨p.2 + p.1, rfl⟩)
  simpa only [mul_assoc, integral_const_mul] using hF.integral_prod_left

end MeasureTheory

/-- Convolution by a compactly supported kernel has compact support when the scalar input
vanishes almost everywhere outside a compact set. -/
lemma HasCompactSupport.convolution_of_ae_eq_zero_off_compact
    {f ρ : EuclideanSpace ℝ (Fin d) → ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hc : HasCompactSupport ρ) (hK : IsCompact K)
    (hs : ∀ᵐ x ∂volume, x ∉ K → f x = 0) : HasCompactSupport (ρ ⋆ f) := by
  let fK := K.indicator f
  have hfK : HasCompactSupport fK := by
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro x hx
    by_contra hxK
    exact hx (by simp [fK, hxK])
  have hae : f =ᵐ[volume] fK := by
    filter_upwards [hs] with x hx
    by_cases hxK : x ∈ K
    · simp [fK, hxK]
    · simp [fK, hxK, hx hxK]
  rw [convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl hae]
  exact hc.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfK
