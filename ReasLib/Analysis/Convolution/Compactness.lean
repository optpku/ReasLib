/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convolution
public import ReasLib.MeasureTheory.Measure.EuclideanDomain

import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.MeanValue
import ReasLib.MeasureTheory.Integral.IntegralKernel

/-!
# Finite nets for convolution on Euclidean domains

Convolution by a fixed compactly supported `C¹` real kernel sends ambient `L¹` balls
to families admitting finite `L¹` nets on bounded open Euclidean domains of finite measure.
-/

public section

noncomputable section

open Filter Set VariationalRegularization
open scoped BoundedContinuousFunction Convolution NNReal Topology

namespace MeasureTheory

variable {d : ℕ}

private theorem exists_finite_convolution_l1_net_of_compact
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (domainMeasure Ω)]
    [hcompactΩ : CompactSpace (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set (Lp ℝ 1 (domainMeasure Ω)), t.Finite ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f), (∫ x, ‖f x‖) ≤ R →
        ∃ v ∈ t, dist (restrictL1 Ω (ρ ⋆ f)
          ((hρ.continuous.integrable_of_hasCompactSupport hc).integrable_convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hf)) v < ε := by
  obtain ⟨M₀, hM₀⟩ := hρ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨L₀, hL₀⟩ :=
    (hρ.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport (hc.fderiv ℝ).norm
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hρlip : LipschitzWith L ρ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hρ.differentiable one_ne_zero)
    intro x
    exact_mod_cast ((hL₀ ⟨x, rfl⟩).trans (le_max_left L₀ 0))
  let k : ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ ρ (x.val - y)
  have hmeas (x : ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
      AEStronglyMeasurable (k x) volume :=
    (hρ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound (x : ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (y : EuclideanSpace ℝ (Fin d)) : ‖k x y‖ ≤ M :=
    (hM₀ ⟨x.val - y, rfl⟩).trans (le_max_left M₀ 0)
  have hlip (y : EuclideanSpace ℝ (Fin d)) :
      LipschitzWith L (fun x : ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦ k x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    simpa only [k, dist_sub_right, Subtype.dist_eq] using hρlip.dist_le_mul (x.val - y) (x'.val - y)
  let A := IntegralKernel.regularize volume k M L hmeas hbound hlip ''
    Metric.closedBall (0 : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) R
  let V : ℝ := (domainMeasure Ω univ).toReal
  let η : ℝ := ε / (V + 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hη : 0 < η := div_pos hε (by linarith)
  have hcompact : IsCompact (closure A) :=
    IntegralKernel.regularize_closedBall_relativelyCompact volume k M L hmeas hbound hlip R
  obtain ⟨s, hsA, hsfinite, hscover⟩ :=
    Metric.finite_approx_of_totallyBounded (totallyBounded_closure.1 hcompact.totallyBounded) η hη
  let center : {b // b ∈ s} → Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun b ↦ Classical.choose (hsA b.property)
  have hcenter (b : {b // b ∈ s}) :
      IntegralKernel.regularize volume k M L hmeas hbound hlip (center b) = b.val :=
    (Classical.choose_spec (hsA b.property)).2
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hc
  let net : {b // b ∈ s} → Lp ℝ 1 (domainMeasure Ω) := fun b ↦
    restrictL1 Ω (ρ ⋆ (center b : EuclideanSpace ℝ (Fin d) → ℝ))
      (hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (memLp_one_iff_integrable.1 (Lp.memLp (center b))))
  refine ⟨Set.range net, @Set.finite_range _ _ net hsfinite.to_subtype, ?_⟩
  intro f hf hfR
  let fLp : Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) := (memLp_one_iff_integrable.2 hf).toLp f
  have hflp : ‖fLp‖ ≤ R := by
    rw [L1.norm_eq_integral_norm]
    exact (le_of_eq (integral_congr_ae
      ((memLp_one_iff_integrable.2 hf).coeFn_toLp.fun_comp (fun t : ℝ ↦ ‖t‖)))).trans hfR
  have hfA : IntegralKernel.regularize volume k M L hmeas hbound hlip fLp ∈ A :=
    ⟨fLp, by simpa [Metric.mem_closedBall, dist_zero_right] using hflp, rfl⟩
  have hcov : ∃ b ∈ s, dist (IntegralKernel.regularize volume k M L hmeas hbound hlip fLp) b < η := by
    simpa [Set.mem_iUnion] using hscover hfA
  obtain ⟨b, hbs, hnear⟩ := hcov
  let b' : {b // b ∈ s} := ⟨b, hbs⟩
  refine ⟨net b', ⟨b', rfl⟩, ?_⟩
  have hconvEq : ρ ⋆ f = ρ ⋆ (fLp : EuclideanSpace ℝ (Fin d) → ℝ) :=
    convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) EventuallyEq.rfl
      (memLp_one_iff_integrable.2 hf).coeFn_toLp.symm
  have huniform (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
      ‖(ρ ⋆ f) x - (ρ ⋆ (center b' : EuclideanSpace ℝ (Fin d) → ℝ)) x‖ ≤
        dist (IntegralKernel.regularize volume k M L hmeas hbound hlip fLp) b := by
    have hbc : IntegralKernel.regularize volume k M L hmeas hbound hlip (center b') = b := hcenter b'
    rw [hconvEq, ← hbc]
    have hd := BoundedContinuousFunction.dist_coe_le_dist
      (f := IntegralKernel.regularize volume k M L hmeas hbound hlip fLp)
      (g := IntegralKernel.regularize volume k M L hmeas hbound hlip (center b'))
      (⟨x, subset_closure hx⟩ : ↥(closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    simpa only [IntegralKernel.regularize_apply, k, convolution_eq_swap,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, dist_eq_norm] using hd
  have hd := dist_restrictL1_le_uniform Ω
    (hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf)
    (hρi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (memLp_one_iff_integrable.1 (Lp.memLp (center b')))) huniform
  have hdist0 : 0 ≤ dist (IntegralKernel.regularize volume k M L hmeas hbound hlip fLp) b := dist_nonneg
  have hηeq : (V + 1) * η = ε := by dsimp [η]; field_simp
  change dist (restrictL1 Ω (ρ ⋆ f) _)
    (restrictL1 Ω (ρ ⋆ (center b' : EuclideanSpace ℝ (Fin d) → ℝ)) _) < ε
  apply lt_of_le_of_lt hd
  change V * _ < ε
  nlinarith

/-- A fixed compactly supported `C¹` real kernel has finite `L¹(Ω)` nets on every
ambient `L¹` ball when `Ω` is a bounded open Euclidean domain of finite measure.
The net centers themselves come from convolutions of functions in the ambient ball. -/
theorem exists_finite_convolution_l1_net (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure (domainMeasure Ω)]
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set (Lp ℝ 1 (domainMeasure Ω)), t.Finite ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Integrable f), (∫ x, ‖f x‖) ≤ R →
        ∃ v ∈ t, dist (restrictL1 Ω (ρ ⋆ f)
          ((hρ.continuous.integrable_of_hasCompactSupport hc).integrable_convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hf)) v < ε :=
  exists_finite_convolution_l1_net_of_compact Ω
    (hcompactΩ := isCompact_iff_compactSpace.1 hΩ.isCompact_closure) hc hρ R hε

end MeasureTheory
