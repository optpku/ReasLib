/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import ReasLib.MeasureTheory.BorelSpace.Continuity

/-!
# Pushforward densities and the inverse Jacobian

For a differentiable bijection from a measurable set onto its image, with
nonvanishing within-derivative determinant, the pushforward of weighted
restricted Haar measure has an explicit density. On the image it is the
original density at the inverse point divided by the absolute Jacobian
determinant there, and elsewhere it is zero. A Euclidean-volume version
applies when the weighted measure is concentrated on the domain.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- For a bijection from a measurable set `A` onto `B` with inverse `ψ` and nonvanishing
within-derivative determinant, the pushforward of Haar measure restricted to `A` and weighted by
`f` has density `f (ψ y) / |(D (ψ y)).det|` on `B` and zero elsewhere. -/
theorem map_restrict_withDensity_eq_withDensity_inv_jacobian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E → NNReal) {A B : Set E} (hA : MeasurableSet A)
    (φ ψ : E → E) (hφ_bij : BijOn φ A B) (hψ_inv : InvOn ψ φ A B)
    (D : E → E →L[ℝ] E) (hD : ∀ x ∈ A, HasFDerivWithinAt φ (D x) A x)
    (hD_ne_zero : ∀ x ∈ A, (D x).det ≠ 0) :
    Measure.map φ ((μ.restrict A).withDensity fun x ↦ (f x : ENNReal)) =
      μ.withDensity
        (B.indicator fun y ↦ ENNReal.ofReal ((f (ψ y) : ℝ) / |(D (ψ y)).det|)) := by
  classical
  let ν := (μ.restrict A).withDensity fun x ↦ (f x : ENNReal)
  let ρ : E → ENNReal := fun y ↦ ENNReal.ofReal ((f (ψ y) : ℝ) / |(D (ψ y)).det|)
  have hB : MeasurableSet B := by
    rw [← hφ_bij.image_eq]
    exact measurable_image_of_fderivWithin hA hD hφ_bij.injOn
  -- Extend the map measurably outside the set carrying the weighted measure.
  let u : E → E := A.piecewise φ 0
  have hφ_diff : DifferentiableOn ℝ φ A := fun x hx ↦ (hD x hx).differentiableWithinAt
  have hu : Measurable u :=
    hφ_diff.continuousOn.measurable_piecewise continuous_zero.continuousOn hA
  have hA_ae : ∀ᵐ x ∂ν, x ∈ A :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hA)
  have hφu : φ =ᵐ[ν] u := hA_ae.mono fun x hx ↦ by simp [u, hx]
  apply Measure.ext fun s hs ↦ ?_
  let g := s.indicator (B.indicator ρ)
  -- Express the target measure on the test set as an integral over the image.
  have hright : μ.withDensity (B.indicator ρ) s = ∫⁻ y in B, g y ∂μ := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator hB]
    apply lintegral_congr_ae
    exact Filter.Eventually.of_forall fun y ↦ by
      by_cases hyB : y ∈ B <;> by_cases hys : y ∈ s <;> simp [g, hyB, hys]
  -- Apply change of variables to the indicator test function.
  have hchange : (∫⁻ y in B, g y ∂μ) =
      ∫⁻ x in A, ENNReal.ofReal |(D x).det| * g (φ x) ∂μ := by
    rw [← hφ_bij.image_eq]
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hD hφ_bij.injOn g
  calc
    Measure.map φ ν s = Measure.map u ν s := by rw [Measure.map_congr hφu]
    _ = ν (u ⁻¹' s) := Measure.map_apply hu hs
    _ = ∫⁻ x in u ⁻¹' s, (f x : ENNReal) ∂(μ.restrict A) :=
      withDensity_apply _ (hu hs)
    _ = ∫⁻ x, (u ⁻¹' s).indicator (fun x ↦ (f x : ENNReal)) x ∂(μ.restrict A) :=
      (lintegral_indicator (hu hs) _).symm
    _ = ∫⁻ x in A, ENNReal.ofReal |(D x).det| * g (φ x) ∂μ := by
      -- On the preimage of the test set, the Jacobian factor cancels the denominator.
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hA] with x hxA
      have hu_eq : u x = φ x := by simp [u, hxA]
      have hBx : φ x ∈ B := hφ_bij.mapsTo hxA
      have hψx : ψ (φ x) = x := hψ_inv.1 hxA
      by_cases hxs : φ x ∈ s
      · have hxus : x ∈ u ⁻¹' s := by simpa only [mem_preimage, hu_eq] using hxs
        have hdet : |(D x).det| ≠ 0 := abs_ne_zero.mpr (hD_ne_zero x hxA)
        rw [indicator_of_mem hxus]
        simp only [g, indicator_of_mem hxs, indicator_of_mem hBx, ρ, hψx,
          ← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ hdet,
          ENNReal.ofReal_coe_nnreal]
      · have hxus : x ∉ u ⁻¹' s := by simpa only [mem_preimage, hu_eq] using hxs
        simp [g, hxs, hxus]
    _ = ∫⁻ y in B, g y ∂μ := hchange.symm
    _ = μ.withDensity (B.indicator ρ) s := hright.symm

/-- If Euclidean volume weighted by a continuous or piecewise continuous density `f` is
concentrated on `A`, and `φ` is a `C¹` bijection from `A` onto `B` with inverse `ψ` and
nonvanishing within-derivative determinant, its pushforward has density
`f (ψ y) / |(fderivWithin ℝ φ A (ψ y)).det|` on `B` and zero elsewhere. The sets `A` and `B`
are each open or closed, and the pieces of the finite continuity cover may be open or closed. -/
theorem map_volume_withDensity_eq_withDensity_inv_jacobian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → NNReal)
    (_hf_regular :
      Continuous f ∨
        ∃ cover : FiniteOpenClosedCover (EuclideanSpace ℝ (Fin n)), ContinuousOnCover f cover)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA_topo : IsOpen A ∨ IsClosed A)
    (hA_null : (volume.withDensity fun x ↦ (f x : ENNReal)) Aᶜ = 0)
    (_hB_topo : IsOpen B ∨ IsClosed B)
    (φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ_bij : BijOn φ A B)
    (hψ_inv : InvOn ψ φ A B)
    (hφ_contdiff : ContDiffOn ℝ 1 φ A)
    (hφ_det_ne_zero : ∀ x ∈ A, (fderivWithin ℝ φ A x).det ≠ 0) :
    Measure.map φ (volume.withDensity fun x ↦ (f x : ENNReal)) =
      volume.withDensity
        (B.indicator fun y ↦
          ENNReal.ofReal ((f (ψ y) : ℝ) / |(fderivWithin ℝ φ A (ψ y)).det|)) := by
  have hA : MeasurableSet A := hA_topo.elim IsOpen.measurableSet IsClosed.measurableSet
  have hA_ae : ∀ᵐ x ∂(volume.withDensity fun x ↦ (f x : ENNReal)), x ∈ A :=
    mem_ae_iff.mpr hA_null
  have hrestrict :
      (volume.restrict A).withDensity (fun x ↦ (f x : ENNReal)) =
        volume.withDensity (fun x ↦ (f x : ENNReal)) := by
    rw [← restrict_withDensity hA, Measure.restrict_eq_self_of_ae_mem hA_ae]
  rw [← hrestrict]
  exact map_restrict_withDensity_eq_withDensity_inv_jacobian volume f hA φ ψ hφ_bij hψ_inv
    (fderivWithin ℝ φ A)
    (fun x hx ↦ (hφ_contdiff.differentiableOn_one x hx).hasFDerivWithinAt) hφ_det_ne_zero

end MeasureTheory
