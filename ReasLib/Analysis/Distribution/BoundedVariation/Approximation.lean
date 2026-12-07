/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Calculus.SmoothCutoff
public import ReasLib.Analysis.Distribution.BoundedVariation.Extension
public import ReasLib.Analysis.Distribution.BoundedVariation.Mollification
public import ReasLib.Analysis.Distribution.TotalVariation.Smooth
public import ReasLib.MeasureTheory.Measure.EuclideanDomain
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Smooth approximation of Euclidean BV functions

On a finite-measure open domain, smooth functions supported compactly inside the domain
approximate BV functions in `L¹`. On bounded BV extension domains, ambient smooth
approximants can also be chosen with a uniform bound on the derivative norm integral
and on the total variation.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

open scoped ContDiff

namespace BV

/-- Cutting an integrable scalar field by a continuous cutoff with values in `[0, 1]`
and equal to one on a compact core bounds the `L¹` error by the norm integral
on the complement of that core in the domain. -/
private lemma cutoffTail_eLpNorm_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {δ : ℝ}
    (hφInt : MeasureTheory.Integrable φ (domainMeasure Ω))
    (hK_compact : IsCompact K)
    (hη_cont : Continuous η)
    (hη_one : Set.EqOn η 1 K)
    (hη_range : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (htail :
      ∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), ‖φ x‖ ∂domainMeasure Ω ≤ δ) :
    MeasureTheory.eLpNorm (fun x ↦ φ x - η x * φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal δ := by
  have hcutoffAesm :
      MeasureTheory.AEStronglyMeasurable (fun x ↦ η x * φ x) (domainMeasure Ω) := by
    -- The cutoff localization is measurable because the cutoff is continuous and `φ` is `L¹`.
    exact hη_cont.aestronglyMeasurable.mul hφInt.aestronglyMeasurable
  have hcutoffInt :
      MeasureTheory.Integrable (fun x ↦ η x * φ x) (domainMeasure Ω) := by
    -- The range restriction `0 ≤ η ≤ 1` keeps the localized field dominated by `|φ|`.
    refine hφInt.norm.mono' hcutoffAesm ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      have hη0 : 0 ≤ η x := (hη_range x).1
      have hη1 : η x ≤ 1 := (hη_range x).2
      have hηnorm : ‖η x‖ ≤ 1 := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hη0] using hη1
      calc
        ‖η x * φ x‖ = ‖η x‖ * ‖φ x‖ := norm_mul _ _
        _ ≤ ‖φ x‖ := by
          nlinarith [hηnorm, norm_nonneg (φ x)]
  have hcutoffErrorInt :
      MeasureTheory.Integrable (fun x ↦ φ x - η x * φ x) (domainMeasure Ω) := by
    -- The cutoff defect is integrable as a difference of two `L¹` scalars.
    exact hφInt.sub hcutoffInt
  have hcutoffError_le :
      ∫ x, ‖φ x - η x * φ x‖ ∂domainMeasure Ω ≤
        ∫ x in ((Ω : Set (EuclideanSpace ℝ (Fin d))) \ K), ‖φ x‖ ∂domainMeasure Ω := by
    let s : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set (EuclideanSpace ℝ (Fin d))) \ K
    have hs_meas : MeasurableSet s := Ω.2.measurableSet.diff hK_compact.isClosed.measurableSet
    have htailInt :
        MeasureTheory.Integrable (s.indicator fun x ↦ ‖φ x‖) (domainMeasure Ω) := by
      -- The tail indicator keeps the integrable norm density in `L¹`.
      exact hφInt.norm.indicator hs_meas
    have hpointwise :
        ∀ᵐ x ∂domainMeasure Ω, ‖φ x - η x * φ x‖ ≤ s.indicator (fun x ↦ ‖φ x‖) x := by
      -- On the compact core the cutoff is exactly `1`; on the tail, `0 ≤ η ≤ 1` bounds the
      -- localization defect by the ambient norm.
      rw [domainMeasure_def]
      refine
        (MeasureTheory.ae_restrict_iff'
          (μ := (MeasureTheory.Measure.euclideanHausdorffMeasure d :
            MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))
          (s := (Ω : Set (EuclideanSpace ℝ (Fin d))))
          Ω.2.measurableSet).2 ?_
      refine Filter.Eventually.of_forall fun x hxΩ ↦ ?_
      by_cases hKx : x ∈ K
      · have hηx : η x = 1 := hη_one hKx
        have hsx : x ∉ s := by
          simp [s, hKx]
        simp [s, hsx, hηx]
      · have hη0 : 0 ≤ η x := (hη_range x).1
        have hη1 : η x ≤ 1 := (hη_range x).2
        have habs : |1 - η x| ≤ 1 := by
          have hnonneg : 0 ≤ 1 - η x := by linarith
          rw [abs_of_nonneg hnonneg]
          linarith
        have hcoeff : ‖1 - η x‖ ≤ 1 := by
          simpa [Real.norm_eq_abs] using habs
        have hnorm :
            ‖φ x - η x * φ x‖ ≤ ‖φ x‖ := by
          have hrewrite : φ x - η x * φ x = (1 - η x) * φ x := by ring
          calc
            ‖φ x - η x * φ x‖ = ‖(1 - η x) * φ x‖ := by rw [hrewrite]
            _ = ‖(1 - η x) • φ x‖ := by simp [smul_eq_mul]
            _ ≤ ‖1 - η x‖ * ‖φ x‖ := norm_smul_le _ _
            _ ≤ ‖φ x‖ := by
                nlinarith [hcoeff, norm_nonneg (φ x)]
        have hsx : x ∈ s := by
          simp [s, hxΩ, hKx]
        simpa [s, Set.indicator_of_mem hsx] using hnorm
    -- Integrate the pointwise tail domination on the restricted domain measure.
    refine
      (MeasureTheory.integral_mono_ae hcutoffErrorInt.norm htailInt hpointwise).trans ?_
    rw [MeasureTheory.integral_indicator hs_meas]
  -- For `p = 1`, convert the integral bound back to the `eLpNorm` normal form.
  calc
    MeasureTheory.eLpNorm (fun x ↦ φ x - η x * φ x) 1 (domainMeasure Ω)
        = ENNReal.ofReal (∫ x, ‖φ x - η x * φ x‖ ∂domainMeasure Ω) := by
            rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm]
            symm
            exact MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hcutoffErrorInt
    _ ≤ ENNReal.ofReal δ := by
          exact ENNReal.ofReal_le_ofReal (hcutoffError_le.trans htail)

/-- Two successive `L¹` errors of at most half a nonnegative budget give a total
error of at most the full budget by the triangle inequality. -/
private lemma smoothApprox_triangle_eLpNorm_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (u : BV Ω)
    {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (hφMem : MeasureTheory.MemLp φ 1 (domainMeasure Ω))
    (hψMem : MeasureTheory.MemLp ψ 1 (domainMeasure Ω))
    (hφ_eLp :
      MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (ε / 2))
    (hψ_eLp :
      MeasureTheory.eLpNorm (fun x ↦ φ x - ψ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (ε / 2)) :
    MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - ψ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε := by
  have hε_half_nonneg : 0 ≤ ε / 2 := by
    linarith
  have huMem : MeasureTheory.MemLp u.toL1 1 (domainMeasure Ω) := by
    exact MeasureTheory.Lp.memLp u.toL1
  have hleft :
      MeasureTheory.AEStronglyMeasurable (fun x ↦ u.toL1 x - φ x) (domainMeasure Ω) :=
    (huMem.sub hφMem).aestronglyMeasurable
  have hright :
      MeasureTheory.AEStronglyMeasurable (fun x ↦ φ x - ψ x) (domainMeasure Ω) :=
    (hφMem.sub hψMem).aestronglyMeasurable
  have hsum :
      MeasureTheory.eLpNorm
          ((fun x ↦ u.toL1 x - φ x) + (fun x ↦ φ x - ψ x))
          1 (domainMeasure Ω) ≤
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) +
          MeasureTheory.eLpNorm (fun x ↦ φ x - ψ x) 1 (domainMeasure Ω) := by
    -- Keep the triangle inequality on the two explicit `L¹` defects, avoiding extra transport.
    exact MeasureTheory.eLpNorm_add_le hleft hright (by simp : (1 : ENNReal) ≤ 1)
  have hrewrite :
      (fun x ↦ u.toL1 x - ψ x) =
        (fun x ↦ u.toL1 x - φ x) + (fun x ↦ φ x - ψ x) := by
    ext x
    simp [Pi.add_apply]
  calc
    MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - ψ x) 1 (domainMeasure Ω)
        = MeasureTheory.eLpNorm
            ((fun x ↦ u.toL1 x - φ x) + (fun x ↦ φ x - ψ x))
            1 (domainMeasure Ω) := by
              rw [hrewrite]
    _ ≤ MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) +
          MeasureTheory.eLpNorm (fun x ↦ φ x - ψ x) 1 (domainMeasure Ω) := hsum
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add hφ_eLp hψ_eLp
    _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add hε_half_nonneg hε_half_nonneg, add_halves]

/-- Multiplying a smooth compactly supported approximant by a smooth cutoff with
compact support inside `Ω` gives an approximant supported compactly inside `Ω`.
If the original approximation error and the cutoff error each use at most half the
`L¹` budget, the resulting error is at most the full budget. -/
private lemma cutoffRestoreSmoothL1Approx
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (u : BV Ω)
    {φ η : EuclideanSpace ℝ (Fin d) → ℝ}
    {ε : ℝ}
    (hε : 0 ≤ ε)
    (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_compact : HasCompactSupport φ)
    (hη_smooth : ContDiff ℝ ∞ η)
    (hη_compact : HasCompactSupport η)
    (hη_subset : tsupport η ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hφ_eLp :
      MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (ε / 2))
    (hcutoffError_eLp :
      MeasureTheory.eLpNorm (fun x ↦ φ x - η x * φ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (ε / 2)) :
    ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧
      tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - ψ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * φ x
  have hφMem : MeasureTheory.MemLp φ 1 (domainMeasure Ω) := by
    -- Smooth compact support places the ambient approximant in `L¹(domainMeasure Ω)`.
    exact hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    -- Multiplying by the smooth cutoff preserves smoothness of the ambient approximant.
    simpa [ψ] using hη_smooth.mul hφ_smooth
  have hψ_compact : HasCompactSupport ψ := by
    -- The restored approximant inherits compact support from the cutoff.
    change HasCompactSupport (η * φ)
    simpa [ψ] using hη_compact.mul_right (f' := φ)
  have hψ_subset : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    -- The topological support of the restored approximant stays inside the cutoff support.
    simpa [ψ] using (tsupport_mul_subset_left (f := η) (g := φ)).trans hη_subset
  have hψMem : MeasureTheory.MemLp ψ 1 (domainMeasure Ω) := by
    -- Smooth compact support keeps the restored approximant in `L¹(domainMeasure Ω)`.
    exact hψ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hψ_compact
  refine ⟨ψ, hψ_smooth, hψ_compact, hψ_subset, ?_⟩
  -- The pure `L¹` estimate is now isolated in a small triangle-inequality helper.
  exact
    smoothApprox_triangle_eLpNorm_le
      (Ω := Ω) (u := u) (φ := φ) (ψ := ψ) (ε := ε) hε
      hφMem hψMem hφ_eLp (by simpa [ψ] using hcutoffError_eLp)

/-- On an open Euclidean domain `Ω` of finite measure, every `BV(Ω)` element admits
smooth approximants with topological support compactly contained in `Ω` and
arbitrarily small `L¹(domainMeasure Ω)` error. -/
theorem exists_smooth_compactSupport_l1_approx
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (u : BV Ω)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧
      HasCompactSupport φ ∧
      tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε := by
  have hε_half : 0 < ε / 2 := by linarith
  -- Approximate in the ambient space first, then restore support inside the domain.
  have huMem : MeasureTheory.MemLp u.toL1 1 (domainMeasure Ω) := by
    exact MeasureTheory.Lp.memLp u.toL1
  obtain ⟨φ, hφ_compact, hφ_smooth, hφ_eLp⟩ :=
    MeasureTheory.MemLp.exist_eLpNorm_sub_le
      (μ := domainMeasure Ω) (p := (1 : ENNReal)) (by simp) (by simp) huMem
      (ε := ε / 2) hε_half
  have hφMem : MeasureTheory.MemLp φ 1 (domainMeasure Ω) := by
    exact hφ_smooth.continuous.memLp_of_hasCompactSupport (μ := domainMeasure Ω) hφ_compact
  have hφInt : MeasureTheory.Integrable φ (domainMeasure Ω) := by
    simpa [MeasureTheory.memLp_one_iff_integrable] using hφMem
  obtain ⟨K, hK_subset, hK_compact, hK_tail⟩ :=
    exists_compact_tail_integral_lt
      (Ω := Ω) (h := fun x ↦ ‖φ x‖) hφInt.norm (fun _ ↦ norm_nonneg _) hε_half
  obtain ⟨η, hη_smooth, hη_compact, hη_subset, hη_one, hη_range⟩ :=
    SmoothCutoff.exists_compact_contDiff_one_on
      (Ω := Ω) hK_compact hK_subset
  have hcutoffError_eLp :
      MeasureTheory.eLpNorm (fun x ↦ φ x - η x * φ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (ε / 2) := by
    exact
      cutoffTail_eLpNorm_le
        (Ω := Ω) (φ := φ) (η := η) (K := K) (δ := ε / 2)
        hφInt hK_compact hη_smooth.continuous hη_one hη_range
        (le_of_lt <| by simpa using hK_tail)
  -- The cutoff product has the required support and combines the two half-budgets.
  exact
    cutoffRestoreSmoothL1Approx
      (Ω := Ω) (u := u) (φ := φ) (η := η) (ε := ε) (le_of_lt hε)
      hφ_smooth hφ_compact hη_smooth hη_compact hη_subset hφ_eLp hcutoffError_eLp

/-- On a bounded BV extension domain `Ω`, smooth functions compactly supported in the
whole space approximate every `u : BV Ω` in `L¹(domainMeasure Ω)` to any positive tolerance.
Their derivative norm integrals over ambient volume are bounded by `C * ‖u‖` with
one nonnegative constant `C` for the domain. No zero boundary trace is imposed on `u`. -/
theorem exists_smooth_compactSupport_approx
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (ε : ℝ), 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
          ENNReal.ofReal ε ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖ := by
  obtain ⟨E, K, C, hK, hC, hext, hsupp, hE⟩ :=
    HasBoundedBVExtension.exists_extension_with_bound Ω
  refine ⟨C, hC, ?_⟩
  intro u ε hε
  let B : ℝ := C * ‖u‖
  have hB : 0 ≤ B := mul_nonneg hC (norm_nonneg u)
  let r : ℝ := ε / (B + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrB : r * B ≤ ε := by
    have heq : r * (B + 1) = ε := by
      dsimp [r]
      exact div_mul_cancel₀ _ (by positivity)
    nlinarith
  let κ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨r / 2, r, by positivity, by linarith⟩
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := κ.normed MeasureTheory.volume
  let f : EuclideanSpace ℝ (Fin d) → ℝ := (E u).toL1
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    MeasureTheory.convolution ρ f (ContinuousLinearMap.lsmul ℝ ℝ) MeasureTheory.volume
  have hf : MeasureTheory.Integrable f := integrable_toL1_top (E u)
  have hφsmooth : ContDiff ℝ ∞ φ :=
    κ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      κ.contDiff_normed hf.locallyIntegrable
  have hsupport : ∀ᵐ x ∂MeasureTheory.volume, x ∉ K → (E u).toL1 x = 0 := by
    simpa only [domainMeasure_top_eq_volume] using hsupp u
  have hφcompact : HasCompactSupport φ :=
    HasCompactSupport.convolution_of_ae_eq_zero_off_compact
      κ.hasCompactSupport_normed hK hsupport
  have hφint : MeasureTheory.Integrable φ :=
    κ.integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hμ : domainMeasure Ω ≤ MeasureTheory.volume := by
    simpa only [domainMeasure_def, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
      (MeasureTheory.Measure.restrict_le_self (μ := (MeasureTheory.volume :
        MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))))
        (s := (Ω : Set (EuclideanSpace ℝ (Fin d)))))
  refine ⟨φ, hφsmooth, hφcompact, ?_, ?_⟩
  · have huInt := MeasureTheory.memLp_one_iff_integrable.1 (MeasureTheory.Lp.memLp u.toL1)
    have hdiff : MeasureTheory.Integrable (fun x ↦ u.toL1 x - φ x) (domainMeasure Ω) :=
      huInt.sub (hφint.mono_measure hμ)
    have herr := integral_norm_sub_convolution_le (E u) hK hsupport
      κ.hasCompactSupport_normed κ.contDiff_normed κ.nonneg_normed κ.integral_normed (by
        simpa only [κ.support_normed_eq] using
          (Metric.ball_subset_closedBall : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆
            Metric.closedBall 0 r))
    have hint : (∫ x, ‖u.toL1 x - φ x‖ ∂domainMeasure Ω) ≤ ε := by
      calc
        _ = ∫ x, ‖f x - φ x‖ ∂domainMeasure Ω := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [hext u] with x hx
          simp only [f, hx]
        _ ≤ ∫ x, ‖f x - φ x‖ ∂MeasureTheory.volume :=
          MeasureTheory.integral_mono_measure hμ
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (hf.sub hφint).norm
        _ ≤ r * ‖E u‖ := herr
        _ ≤ r * B := mul_le_mul_of_nonneg_left (hE u) hr.le
        _ ≤ ε := hrB
    rw [MeasureTheory.eLpNorm_one_eq_lintegral_enorm,
      ← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hdiff]
    exact ENNReal.ofReal_le_ofReal hint
  · exact (integral_norm_fderiv_convolution_le (E u) κ.hasCompactSupport_normed
      κ.contDiff_normed κ.nonneg_normed κ.integral_normed hφcompact).trans (hE u)

/-- On a bounded BV extension domain `Ω`, ambient smooth compactly supported approximants
can meet independent positive budgets `δ` for the `L¹(domainMeasure Ω)` error and `η`
for the excess of the ambient derivative norm integral above `C * ‖u‖`.
The nonnegative constant `C` is uniform over BV inputs and both budgets. -/
theorem exists_smooth_compactSupport_approx_twoBudgets
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (δ η : ℝ), 0 < δ → 0 < η →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal δ ∧
        (∫ x, ‖fderiv ℝ φ x‖ ∂MeasureTheory.volume) ≤ C * ‖u‖ + η := by
  obtain ⟨C, hC, happrox⟩ := exists_smooth_compactSupport_approx (Ω := Ω)
  refine ⟨C, hC, ?_⟩
  intro u δ η hδ hη
  obtain ⟨φ, hs, hc, herr, hd⟩ := happrox u δ hδ
  exact ⟨φ, hs, hc, herr, hd.trans (by linarith)⟩

/-- On a bounded BV extension domain `Ω`, ambient smooth compactly supported approximants
have arbitrarily small `L¹(domainMeasure Ω)` error. The real total variation of the
approximant's whole-space `L¹` class is bounded by `C * ‖u‖` with one nonnegative
constant `C` for the domain. -/
theorem exists_smooth_compactSupport_approx_tv
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : BV Ω) (ε : ℝ), 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ∃ hφ : MeasureTheory.MemLp φ 1
          (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))),
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        MeasureTheory.eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤ ENNReal.ofReal ε ∧
        (totalVariation (hφ.toLp φ)).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC, happrox⟩ := exists_smooth_compactSupport_approx (Ω := Ω)
  refine ⟨C, hC, ?_⟩
  intro u ε hε
  obtain ⟨φ, hs, hc, herr, hd⟩ := happrox u ε hε
  have hm : MeasureTheory.MemLp φ 1
      (domainMeasure (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))) :=
    hs.continuous.memLp_of_hasCompactSupport hc
  refine ⟨φ, hm, hs, hc, herr, ?_⟩
  have heq := totalVariation_toReal_eq_integral_norm_fderiv
    (Ω := (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))))
    (hs.of_le (by simp)) hc (Set.subset_univ _)
  simp only [domainMeasure_top_eq_volume] at heq
  exact heq.trans_le hd

open Filter MeasureTheory
open scoped Topology

/-- On a bounded BV extension domain `Ω`, every `u : BV Ω` has a sequence of ambient
smooth compactly supported approximants with `L¹(domainMeasure Ω)` error at most
`1 / (n + 1)` at index `n`. Their derivative norm integrals over ambient volume are
at most `C * ‖u‖` for one nonnegative constant `C` uniform in `u` and `n`.
The supports may meet the boundary of `Ω`. -/
theorem exists_smooth_compactSupport_recovery_seq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    [HasBoundedBVExtension Ω] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : BV Ω,
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
        ∀ n : ℕ,
          ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n) ∧
          eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
            ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
          (∫ x, ‖fderiv ℝ (φ n) x‖ ∂volume) ≤ C * ‖u‖ := by
  classical
  obtain ⟨C, hC, happrox⟩ := exists_smooth_compactSupport_approx (Ω := Ω)
  refine ⟨C, hC, ?_⟩
  intro u
  have h : ∀ n : ℕ, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun x ↦ u.toL1 x - φ x) 1 (domainMeasure Ω) ≤
        ENNReal.ofReal (1 / (n + 1 : ℝ)) ∧
      (∫ x, ‖fderiv ℝ φ x‖ ∂volume) ≤ C * ‖u‖ :=
    fun n ↦ happrox u (1 / (n + 1 : ℝ)) (by positivity)
  choose φ hφ using h
  exact ⟨φ, hφ⟩

/-- A sequence of ambient smooth functions with `L¹(domainMeasure Ω)` error at most
`1 / (n + 1)` from `u.toL1` converges in measure on `Ω` to `u.toL1`, regardless of
the supports of the approximants. -/
theorem tendstoInMeasure_of_reciprocal_l1Error
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : BV Ω) (φ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hs : ∀ n, ContDiff ℝ ∞ (φ n))
    (herr : ∀ n, eLpNorm (fun x ↦ u.toL1 x - φ n x) 1 (domainMeasure Ω) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ))) :
    TendstoInMeasure (domainMeasure Ω) φ atTop u.toL1 := by
  have hbound (n : ℕ) : eLpNorm (fun x ↦ φ n x - u.toL1 x) 1 (domainMeasure Ω) ≤
      ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    change eLpNorm (φ n - (u.toL1 : EuclideanSpace ℝ (Fin d) → ℝ)) 1 (domainMeasure Ω) ≤ _
    rw [eLpNorm_sub_comm]
    exact herr n
  have hupper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))
  have hlim : Tendsto (fun n ↦ eLpNorm (fun x ↦ φ n x - u.toL1 x) 1 (domainMeasure Ω))
      atTop (nhds 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ bot_le) hbound
  exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    (fun n ↦ (hs n).continuous.aestronglyMeasurable) (Lp.aestronglyMeasurable u.toL1) hlim

end BV
end VariationalRegularization
