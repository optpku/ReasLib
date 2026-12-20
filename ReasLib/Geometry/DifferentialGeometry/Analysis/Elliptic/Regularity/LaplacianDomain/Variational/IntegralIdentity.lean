/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.Identity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.WeakPartialLimit
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.ToLpChartBridge
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.GradientH1LipschitzBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Variational.SmoothApproximation


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace LaplacianDomainVariationalIdentityIntegralForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1ComplFromDom
open DifferentialGeometry.Analysis.Laplacian.ChartPulledIntegralContinuity
open DifferentialGeometry.Analysis.Laplacian.ChartPushedWeakPartialOnVolume
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimit
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalLimitGeneral
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainVariationalIdentity
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitz
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : EuclN → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp f 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  refine (memLp_euclideanChartMeasure_iff_of_ae_zero_off g α hf_cs hf_support
    (Filter.Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx)).mpr ?_
  exact (hf_cont.memLp_of_hasCompactSupport hf_cs).restrict _

private def principalMultiplier
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (ψ : EuclN → ℝ) : EuclN → ℝ :=
  fun y =>
    ∑ j : Fin (Module.finrank ℝ E),
      invGramOnEuclid (I := I) g α i j y *
        (fderiv ℝ ψ y) (EuclideanSpace.single j 1)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    {y : EuclN} (hy : y ∉ tsupport ψ) :
    principalMultiplier (I := I) (M := M) g α i ψ y = 0 := by
  simp [principalMultiplier, fderiv_of_notMem_tsupport ℝ hy]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContinuousOn (principalMultiplier (I := I) (M := M) g α i ψ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold principalMultiplier
  refine continuousOn_finsetSum _ fun j _ => ?_
  have h_inv : ContinuousOn (invGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    (invGramOnEuclid_contDiffOn (I := I) g α i j).continuousOn
  have hψ1 : ContDiff ℝ (1 : ℕ∞) ψ := hψ.of_le (by
      have h1 : (1 : ℕ∞) ≤ (⊤ : ℕ∞) := le_top
      exact_mod_cast h1)
  have h_fder : Continuous (fun y : EuclN =>
      (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) :=
    (hψ1.continuous_fderiv (by norm_cast)).clm_apply continuous_const
  exact h_inv.mul h_fder.continuousOn

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma principalMultiplier_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Continuous (principalMultiplier (I := I) (M := M) g α i ψ) := by
  refine continuous_of_tsupport fun y hy => ?_
  have hy' : y ∈ tsupport ψ := by
    contrapose! hy
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with x hx
    exact principalMultiplier_eq_zero_off_tsupport g α i hx
  exact (principalMultiplier_continuousOn g α i hψ).continuousAt
    ((Sobolev.Chart.chartTargetEuclid_isOpen (I := I) α).mem_nhds (hψ_support hy'))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ_cs : HasCompactSupport ψ) :
    HasCompactSupport (principalMultiplier (I := I) (M := M) g α i ψ) := by
  classical
  refine HasCompactSupport.intro (hψ_cs : IsCompact (tsupport ψ)) (fun y hy => ?_)
  exact principalMultiplier_eq_zero_off_tsupport (I := I) (M := M) g α i hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma principalMultiplier_tsupport_subset
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (principalMultiplier (I := I) (M := M) g α i ψ) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  refine subset_trans ?_ hψ_support
  refine (closure_minimal ?_ (isClosed_tsupport _))
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyψ
  exact hy (principalMultiplier_eq_zero_off_tsupport (I := I) (M := M) g α i hyψ)

private noncomputable def principalMultiplierLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  (continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (I := I) (M := M) g α
    (principalMultiplier_continuous (I := I) (M := M) g α i hψ hψ_support)
    (principalMultiplier_hasCompactSupport (I := I) (M := M) g α i hψ_cs)
    (principalMultiplier_tsupport_subset (I := I) (M := M) g α i hψ_support)).toLp _

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
private lemma principalMultiplierLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ((principalMultiplierLp (I := I) (M := M) g α i hψ hψ_cs hψ_support :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      principalMultiplier (I := I) (M := M) g α i ψ := by
  unfold principalMultiplierLp
  exact MemLp.coeFn_toLp _

private noncomputable def massMultiplierLp
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  (continuous_compactSupport_memLp_chartPulledWeighted_restrict
    (I := I) (M := M) g α hψ.continuous hψ_cs hψ_support).toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
private lemma massMultiplierLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ((massMultiplierLp (I := I) (M := M) g α hψ hψ_cs hψ_support :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      ψ := by
  unfold massMultiplierLp
  exact MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [CompactSpace M] in
lemma setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume
    (g : SmoothRiemannianMetric I M) (α : M) (f : EuclN → ℝ) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α, f y
        ∂(chartPulledWeightedMeasure (I := I) g α) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * f y ∂(volume : Measure EuclN) := by
  exact integral_euclideanChartMeasure g α f

noncomputable def chartPushedLpFromLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α)) :=
  chartPartitionPullback g α (chartAtlasPOU I M) u

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushedLpFromLp_coeFn
    (g : SmoothRiemannianMetric I M) (α : M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ((chartPushedLpFromLp (I := I) (M := M) g α u :
        Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) =ᵐ[
        (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
        (chartAtlasPOU I M) α (u : M → ℝ) := by
  exact chartPartitionPullback_coeFn g α (chartAtlasPOU I M) u (EventuallyEq.refl _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushedLpFromLp_tendsto
    (g : SmoothRiemannianMetric I M) (α : M)
    {u : ℕ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {u_lim : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h_tendsto : Tendsto u atTop (𝓝 u_lim)) :
    Tendsto (fun n => chartPushedLpFromLp (I := I) (M := M) g α (u n))
      atTop (𝓝 (chartPushedLpFromLp (I := I) (M := M) g α u_lim)) := by
  exact ((chartPartitionPullback (F := ℝ) (p := 2) g α (chartAtlasPOU I M)).continuous.tendsto
    u_lim).comp h_tendsto

local notation "Idx" => Fin (Module.finrank ℝ E)

omit [NeZero (Module.finrank ℝ E)] in
/-- A single weighted pairing works for smooth representatives and for their
limits in the Sobolev completion. -/
private lemma chartBilinear_eq_inner
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ chartTargetEuclid (I := I) α)
    (u : H1Compl g) {w : EuclN → ℝ} {D : Idx → EuclN → ℝ}
    (hw : chartPushedLpFromLp g α (H1ComplToLp g u) =ᵐ[
      (chartPulledWeightedMeasure g α).restrict (chartTargetEuclid (I := I) α)] w)
    (hD : ∀ i, chartPushedWeakPartialLp g α i (chartPushedPartialLipschitzCanonical g α i) u =ᵐ[
      (chartPulledWeightedMeasure g α).restrict (chartTargetEuclid (I := I) α)] D i) :
    (∫ y in chartTargetEuclid (I := I) α, ∑ i, ∑ j,
      weightedInvGramOnEuclid g α i j y * D i y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) +
    (∫ y in chartTargetEuclid (I := I) α, densityOnEuclid g α y * w y * ψ y) =
    (∑ i, inner ℝ (principalMultiplierLp g α i hψ hc hs)
      (chartPushedWeakPartialLp g α i (chartPushedPartialLipschitzCanonical g α i) u)) +
      inner ℝ (massMultiplierLp g α hψ hc hs)
        (chartPushedLpFromLp g α (H1ComplToLp g u)) := by
  let P := fun i => principalMultiplierLp g α i hψ hc hs
  let G := fun i => chartPushedWeakPartialLp g α i
    (chartPushedPartialLipschitzCanonical g α i) u
  let ν := (chartPulledWeightedMeasure g α).restrict (chartTargetEuclid (I := I) α)
  congr 1
  · have he : (fun y => ∑ i, ∑ j,
        weightedInvGramOnEuclid g α i j y * D i y * fderiv ℝ ψ y (EuclideanSpace.single j 1)) =
        fun y => densityOnEuclid g α y * ∑ i, D i y * principalMultiplier g α i ψ y := by
      funext y
      simp only [principalMultiplier, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold weightedInvGramOnEuclid
      ring
    rw [he, ← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume]
    have hi (i : Idx) (_ : i ∈ Finset.univ) :
        Integrable (fun y => inner ℝ (P i y) (G i y)) ν :=
      L2.integrable_inner (P i) (G i)
    simp_rw [L2.inner_def]
    rw [← integral_finsetSum Finset.univ hi]
    refine integral_congr_ae ?_
    have hp := ae_all_iff.mpr fun i => principalMultiplierLp_coeFn g α i hψ hc hs
    filter_upwards [hp, ae_all_iff.mpr hD] with y hy hd
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [P, G]
    rw [hy i, hd i, Real.inner_apply, mul_comm]
  · have he : (fun y => densityOnEuclid g α y * w y * ψ y) =
        fun y => densityOnEuclid g α y * (w y * ψ y) := funext fun _ => mul_assoc _ _ _
    rw [he, ← setIntegral_chartPulledWeighted_eq_setIntegral_density_mul_volume, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, massMultiplierLp_coeFn g α hψ hc hs] with y hy hψy
    rw [hy, hψy, Real.inner_apply, mul_comm]

omit [NeZero (Module.finrank ℝ E)] in
private lemma rhs_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    (g : SmoothRiemannianMetric I M) (α : M)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {v : ℕ → SmoothScalar g}
    (h_v_tendsto :
      Tendsto (fun n => smoothToH1Compl (I := I) (M := M) g (v n))
        atTop (𝓝 u_h)) :
    Tendsto (fun n =>
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            ((pouScalar (I := I) (M := M) α (v n)).oneSubLapClassical.toFun)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
            ψ y ∂(volume : Measure EuclN))
      atTop (𝓝 (chartPulledIntegralCLM (I := I) (M := M) g α
        (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
        (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
        (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
        (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h))) := by
  have h₁ := chartPulledIntegralCLM_smoothMulLp_oneSubLap_tendsto
    g α hψ hψ_cs hψ_support hu_h h_v_tendsto
  have h₂ := chartPulledIntegralCLM_gradInnerSmooth_tendsto
    g α hψ hψ_cs hψ_support h_v_tendsto
  have h₃ := chartPulledIntegralCLM_smoothMulLp_tendsto
    g α hψ hψ_cs hψ_support h_v_tendsto
  rw [← laplacianDomain_variational_identity_clm_form g α hu_h hψ hψ_cs hψ_support]
  refine ((h₁.sub (h₂.const_mul 2)).sub h₃).congr' (Eventually.of_forall fun n => ?_)
  have he := chartPulledIntegralCLM_smoothToLp g α
    (densityPsi_cont (g := g) (α := α) hψ hψ_support)
    (densityPsi_cs (g := g) (α := α) hψ_cs)
    (densityPsi_support (g := g) (α := α) hψ_support)
    (pouScalar (I := I) α (v n)).oneSubLapClassical
  rw [smoothToLp_pouScalar_oneSubLap_eq_fHLeibniz, fHLeibniz_smoothToH1Compl] at he
  simp only [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, smul_eq_mul] at he
  refine he.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
  ring

theorem laplacianDomain_variational_identity
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} (hu_h : u_h ∈ laplacianDomain (I := I) (M := M) g)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        weightedInvGramOnEuclid (I := I) g α i j y *
          ((chartPushedWeakPartialLp (I := I) (M := M) g α i
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α i) u_h :
            Lp ℝ 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
              (chartTargetEuclid (I := I) (M := M) α))) : EuclN → ℝ) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
        DifferentialGeometry.Analysis.Sobolev.Chart.chartPushed (I := I) (M := M)
          (chartAtlasPOU I M) α
          (((H1ComplToLp (I := I) (M := M) g u_h) :
            Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) y * ψ y
      ∂(volume : Measure EuclN)) =
    chartPulledIntegralCLM (I := I) (M := M) g α
      (densityPsi_cont (I := I) (M := M) (g := g) (α := α) hψ hψ_support)
      (densityPsi_cs (I := I) (M := M) (g := g) (α := α) hψ_cs)
      (densityPsi_support (I := I) (M := M) (g := g) (α := α) hψ_support)
      (leibnizCompensatedSource (I := I) (M := M) g α u_h hu_h) := by
  obtain ⟨v, hv⟩ := exists_smooth_approx_seq g u_h
  let L : H1Compl g → ℝ := fun u =>
    (∑ i, inner ℝ (principalMultiplierLp g α i hψ hψ_cs hψ_support)
      (chartPushedWeakPartialLp g α i (chartPushedPartialLipschitzCanonical g α i) u)) +
    inner ℝ (massMultiplierLp g α hψ hψ_cs hψ_support)
      (chartPushedLpFromLp g α (H1ComplToLp g u))
  have hL : Continuous L := by
    refine Continuous.add (continuous_finsetSum _ fun i _ =>
      continuous_const.inner (𝕜 := ℝ) (chartPushedWeakPartialLp_continuous g α i _)) ?_
    exact continuous_const.inner (𝕜 := ℝ)
      ((chartPartitionPullback (F := ℝ) (p := 2) g α (chartAtlasPOU I M)).continuous.comp
        (H1ComplToLp g).continuous)
  have hr := rhs_smooth_tendsto_chartPulledIntegralCLM_fHLeibniz
    g α hψ hψ_cs hψ_support hu_h hv
  refine (chartBilinear_eq_inner g α hψ hψ_cs hψ_support u_h
    (chartPushedLpFromLp_coeFn g α _) (fun _ => EventuallyEq.refl _ _)).trans ?_
  refine tendsto_nhds_unique ((hL.tendsto _).comp hv)
    (hr.congr' (Eventually.of_forall fun n => ?_))
  refine (laplacianDomain_variational_identity_smooth_case g α (v n)
    hψ hψ_cs hψ_support).symm.trans ?_
  refine chartBilinear_eq_inner g α hψ hψ_cs hψ_support (smoothToH1Compl g (v n))
    ?_ (fun i => chartPushedWeakPartialLp_smoothToH1Compl_eq_partial g α i (v n))
  rw [H1ComplToLp_smoothToH1Compl]
  exact chartPartitionPullback_coeFn g α (chartAtlasPOU I M) _ (MemLp.coeFn_toLp (v n).memLp_two)

end LaplacianDomainVariationalIdentityIntegralForm
end Laplacian
end Analysis
end DifferentialGeometry

end
