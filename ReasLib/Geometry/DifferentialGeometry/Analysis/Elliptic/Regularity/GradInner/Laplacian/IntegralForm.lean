/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.SmoothCase.LpClass
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Bochner.PolarisedLp
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerVariationalIntegralForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianVariational
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaChristoffelDischarge
open DifferentialGeometry.Analysis.Laplacian.HessianBridgeSmoothLp
open DifferentialGeometry.Analysis.Laplacian.BochnerPolarisedLp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
/-- The symmetric resolvent tested on a smooth scalar. -/
theorem inner_oneSubLap_of_resolvent
    (g : SmoothRiemannianMetric I M)
    {A f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h : A = resolventL2 g f) (w : SmoothScalar g) :
    ⟪A, smoothToLp g w.oneSubLapClassical⟫_ℝ = ⟪smoothToLp g w, f⟫_ℝ := by
  rw [h, resolventL2_symm, resolventL2_smoothToLp_oneSubLap, real_inner_comm]

omit [NeZero (Module.finrank ℝ E)] in
/-- The weak equation allows any almost everywhere representatives on both sides. -/
theorem integral_oneSubLap_of_resolvent
    (g : SmoothRiemannianMetric I M)
    {A f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (h : A = resolventL2 g f) {a b : M → ℝ}
    (ha : A =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] a)
    (hb : f =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] b)
    (w : SmoothScalar g) :
    ∫ x, a x * (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x * b x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have he := inner_oneSubLap_of_resolvent g h w
  rw [L2.inner_def, L2.inner_def] at he
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ha, MemLp.coeFn_toLp w.oneSubLapClassical.memLp_two] with x hx hw
    change a x * w.oneSubLapClassical.toFun x =
      w.oneSubLapClassical.memLp_two.toLp _ x * A x
    rw [hx, hw, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hb, MemLp.coeFn_toLp w.memLp_two] with x hx hw
    change f x * w.memLp_two.toLp _ x = _
    rw [hx, hw, mul_comm]

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_oneSubLap_smooth_comm
    (g : SmoothRiemannianMetric I M) (v w : SmoothScalar g) :
    ∫ x, v.toFun x * w.oneSubLapClassical.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x * v.oneSubLapClassical.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
  integral_oneSubLap_of_resolvent g (resolventL2_smoothToLp_oneSubLap g v).symm
    (MemLp.coeFn_toLp v.memLp_two) (MemLp.coeFn_toLp v.oneSubLapClassical.memLp_two) w

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_oneSubLap_of_laplacianDomain
    (g : SmoothRiemannianMetric I M) (u : laplacianDomain g) (w : SmoothScalar g) :
    ∫ x, H1ComplToLp g u x * w.oneSubLapClassical.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x * laplacianDomain.preimage g u x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have he : H1ComplToLp g u = resolventL2 g (laplacianDomain.preimage g u) := by
    rw [resolventL2_apply, resolvent_laplacianDomain_preimage_eq]
  exact integral_oneSubLap_of_resolvent g he .rfl .rfl w

variable [SigmaCompactSpace M]

/-- The only geometric hypothesis is the Christoffel correction on each chart. -/
theorem gradInnerCLM_eq_resolventL2_of_christoffel
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h : christoffelDischargeSmoothCase g φ v) :
    gradInnerCLM g φ (smoothToH1Compl g v) =
      resolventL2 g (gradInnerLaplacianRhs g φ (smoothToH1Compl_mem_laplacianDomainPow g 2 v)) := by
  have he := gradInnerLaplacianRhs_smooth_of_hessPairing g φ v
    (hessPairingLpOnLapDom_eq_hessPairingSmoothLp_smoothCase_of_discharge g φ v h)
  rw [he, resolventL2_smoothToLp_oneSubLap, gradInnerCLM_smoothToH1Compl_eq_smoothToLp]

theorem integral_gradInner_oneSubLap_smooth_eq_integral_rhs_smooth_of_pairing
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_discharge : christoffelDischargeSmoothCase (I := I) (M := M) g φ v)
    (w : SmoothScalar g) :
    ∫ x, ((gradInnerCLM (I := I) (M := M) g φ
              (smoothToH1Compl (I := I) (M := M) g v) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((gradInnerLaplacianRhs (I := I) (M := M) g φ
                (smoothToH1Compl_mem_laplacianDomainPow g 2 v) :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact integral_oneSubLap_of_resolvent g
    (gradInnerCLM_eq_resolventL2_of_christoffel g φ v h_discharge) .rfl .rfl w

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_gradInner_oneSubLap_of_tendsto
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {ι : Type*} {L : Filter ι} [L.NeBot] {u : H1Compl g}
    {f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (v : ι → SmoothScalar g)
    (hu : Tendsto (fun i => smoothToH1Compl g (v i)) L (𝓝 u))
    (hf : Tendsto (fun i => smoothToLp g
      (gradInnerSmoothBundle g φ (v i)).oneSubLapClassical) L (𝓝 f))
    (w : SmoothScalar g) :
    ∫ x, gradInnerCLM g φ u x * w.oneSubLapClassical.toFun x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x * f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
  integral_oneSubLap_of_resolvent g
    (gradInnerCLM_eq_resolventL2_of_tendsto g φ v hu hf) .rfl .rfl w

end GradInnerVariationalIntegralForm
end Laplacian
end Analysis
end DifferentialGeometry

end
