/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.VariationalData
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion

/-! # The Laplacian commutator under chart localization -/

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open LaplacianDomainVariationalIdentityIntegralForm

/-- The cutoff commutator is a continuous operator into chart L².
All representatives, smooth or weak, come from this operator. -/
def chartCutoffResidual (g : SmoothRiemannianMetric I M) (α : M) :
    H1Compl g →L[ℝ] Lp ℝ 2 ((chartPulledWeightedMeasure g α).restrict
      (chartTargetEuclid (I := I) α)) :=
  (chartWeightedPullback g α).comp
    (oneSubLapCommutator g (chartAtlasPOU I M α))

omit [NeZero (Module.finrank ℝ E)] in
theorem chartCutoffResidual_smooth (g : SmoothRiemannianMetric I M)
    (α : M) (v : SmoothScalar g) :
    chartCutoffResidual g α (smoothToH1Compl g v) =ᵐ[volume.restrict (chartTargetEuclid (I := I) α)]
      chartPushedRaw I α (fun x =>
        -(2 * g.inner x (gradFun g (chartAtlasPOU I M α) x) (gradFun g v.toFun x)) -
          laplacianOfChartPOU g α x * v.toFun x) := by
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
  let Δρ := laplacianOfChartPOU g α
  refine Filter.EventuallyEq.trans ((ae_euclideanChartMeasure_iff g α).mp (chartWeightedPullback_coeFn_raw g α
    (oneSubLapCommutator g ρ (smoothToH1Compl g v)))) ?_
  apply chartPushedRaw_aeEq g α
  rw [oneSubLapCommutator_apply,
    gradInnerCLM_smoothToH1Compl, H1ComplToLp_smoothToH1Compl]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [Lp.coeFn_neg ((2 : ℝ) • gradInnerSmooth g ρ v),
    Lp.coeFn_smul (2 : ℝ) (gradInnerSmooth g ρ v), gradInnerSmooth_coeFn g ρ v,
    smoothMulLp_apply_coeFn g Δρ (smoothToLp g v), v.memLp_two.coeFn_toLp] with x hn hs hg hm hv
  change ((-((2 : ℝ) • gradInnerSmooth g ρ v) : Lp ℝ 2 (riemannianVolumeMeasure I M g)) x) -
    smoothMulLp g Δρ (smoothToLp g v) x = _
  change smoothToLp g v x = _ at hv
  rw [hn, Pi.neg_apply, hs, Pi.smul_apply, smul_eq_mul, hg, hm, hv]

/-- The chart source splits into the localized preimage and the commutator.
This identity holds already on the first operator domain. -/
theorem laplacianDomain_source_ae (g : SmoothRiemannianMetric I M)
    {u : H1Compl g} (hu : u ∈ laplacianDomain g) (α : M) :
    (chartBilinearH1ComplDataOfLaplacianDomain g α hu).fChart =ᵐ[
      volume.restrict (chartTargetEuclid (I := I) α)]
      chartPushed (chartAtlasPOU I M) α (laplacianDomain.preimage g ⟨u, hu⟩ : M → ℝ) +
        (chartCutoffResidual g α u : EuclN → ℝ) := by
  let f := laplacianDomain.preimage g ⟨u, hu⟩
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
  apply (ae_euclideanChartMeasure_iff g α).mp
  change (chartWeightedPullback g α (leibnizCompensatedSource g α u hu) : EuclN → ℝ) =ᵐ[_] _
  rw [leibnizCompensatedSource, productSource, map_add]
  refine (Lp.coeFn_add _ _).trans ?_
  exact (chartPushedLpFromLp_coeFn g α f).add (EventuallyEq.refl _ _)

end Laplacian
end Analysis
end DifferentialGeometry

end
