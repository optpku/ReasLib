/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartRicciDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.LieDerivative.RemainderOrderSplit
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function MeasureTheory Bundle
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace RicciLinearization

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartLieDeTurckComp (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain δ δ') :
    HasDerivAt
      (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j y)
      (deriv (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j y) s₀)
          s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have hjoint : ContDiffAt ℝ ∞
      (fun r : ℝ × E =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) g_bg x i j r.2)
      (s₀, y) :=
    chartLieDeTurckComp_joint_contDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ') x hG g_bg i j hs₀
      hy
  have hcomp : (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j y) =
      (fun r : ℝ × E =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) g_bg x i j r.2)
        ∘ (fun s : ℝ => (s, y)) := by funext s; rfl
  rw [hcomp]
  exact ((hjoint.comp s₀ ((contDiffAt_id).prodMk contDiffAt_const)).differentiableAt
    (by simp)).hasDerivAt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartDeTurckVFComp (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain δ δ') :
    HasDerivAt
      (fun s : ℝ =>
        chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y)
      (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k y) s₀ := by
  classical
  have heq : (fun s : ℝ =>
        chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y) =
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b y *
          (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k y -
            chartChristoffel (I := I) g_bg x a b k y)) := by
    funext s; rw [chartDeTurckVFComp_def]
  rw [heq]
  have hd : HasDerivAt
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b y *
          (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x a b k y -
            chartChristoffel (I := I) g_bg x a b k y))
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x a p y *
                realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q y *
                chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x q b y)) *
            (chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x a b k y -
              chartChristoffel (I := I) g_bg x a b k y) +
          chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x a b y *
            ((1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
              ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
                    chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k p y *
                      realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q y *
                      chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x q l y)) *
                  chartChristoffelBracket (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x a b l y +
                chartInvGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k l y *
                  (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
                      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l b) y +
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b
                      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x l a) y -
                    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
                      (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b) y)))))
      s₀ := by
    refine HasDerivAt.fun_sum (fun a _ => ?_)
    refine HasDerivAt.fun_sum (fun b _ => ?_)
    have hG := hasDerivAt_metricPerturbationPath_chartInvGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x a b hy hs₀
    have hΓ := hasDerivAt_metricPerturbationPath_chartChristoffel (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x a b k hy hs₀
    have hΓbg : HasDerivAt (fun _ : ℝ => chartChristoffel (I := I) g_bg x a b k y) 0 s₀ :=
      hasDerivAt_const s₀ _
    have hprod := hG.mul (hΓ.sub hΓbg)
    refine hprod.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  refine hd.congr_deriv ?_
  rw [deTurckVFDerivRaw, chartLinearizedDeTurckVFPrincipalRaw, deTurckVFFirstOrderCorrectionRaw,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [chartLinearizedChristoffelPrincipalRaw, christoffelFirstOrderCorrectionRaw,
    Finset.sum_add_distrib]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_partial_chartDeTurckVFComp (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain δ δ') :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (fun y' => chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y')
          y)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k) y) s₀ := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' x
  have hjoint := chartDeTurckVFComp_joint_contDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ')
    x hG g_bg k hs₀ hy
  have hcomm := DifferentialGeometry.Tensor.Coordinates.partialDeriv.time_commute
    (fun r : ℝ × E =>
      chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) g_bg x k r.2)
    m s₀ y hjoint
  have hderiv_eq : (fun y' => deriv (fun s : ℝ =>
        chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y') s₀)
      =ᶠ[nhds y]
      (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y' hy'
    exact (hasDerivAt_metricPerturbationPath_chartDeTurckVFComp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      g_bg x k hy' hs₀).deriv
  have hval : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (fun y' => deriv (fun s : ℝ =>
        chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y') s₀) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k) y := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [Filter.EventuallyEq.fderiv_eq hderiv_eq]
  exact hcomm.congr_deriv hval

def lieDeTurckChartSlope (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E))
    (s₀ : ℝ) (y : E) : ℝ :=
  lieDeTurckSlopeExprRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j y

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem hasDerivAt_metricPerturbationPath_chartLieDeTurckComp_chartSlope (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) {s₀ : ℝ}
    (hs₀ : s₀ ∈ metricPerturbationPathDomain δ δ') :
    HasDerivAt
      (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j y)
      (lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j s₀ y) s₀ := by
  classical
  have heq : (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j y) =
      (fun s : ℝ =>
        (∑ k : Fin (Module.finrank ℝ E),
            chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
            chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k j y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun y' =>
                  chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y')
                    y)
        + (∑ k : Fin (Module.finrank ℝ E),
            chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun y' =>
                  chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y')
                    y)) := by
    funext s; rw [chartLieDeTurckComp_def]
  rw [heq]
  have hT1 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i j) y)
      (∑ k : Fin (Module.finrank ℝ E),
        (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
            (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x i j) y +
          chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i j) y)) s₀ := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hW := hasDerivAt_metricPerturbationPath_chartDeTurckVFComp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      g_bg x k hy hs₀
    have hGr := hasDerivAt_metricPerturbationPath_partial_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x i j k hy hs₀
    exact hW.mul hGr
  have hT2 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' =>
              chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y') y)
      (∑ k : Fin (Module.finrank ℝ E),
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x k j y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y' =>
                chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x k y') y
                  +
          chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x k j y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k) y)) s₀ := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hGr := hasDerivAt_metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x k j y hs₀
    have hW := hasDerivAt_metricPerturbationPath_partial_chartDeTurckVFComp (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' g_bg x i k hy hs₀
    exact hGr.mul hW
  have hT3 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' =>
              chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x k y') y)
      (∑ k : Fin (Module.finrank ℝ E),
        (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x i k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' =>
                chartDeTurckVFComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x k y') y
                  +
          chartGramOnE (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x i k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (deTurckVFDerivRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
                (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) k) y)) s₀ := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hGr := hasDerivAt_metricPerturbationPath_chartGramOnE (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x i k y hs₀
    have hW := hasDerivAt_metricPerturbationPath_partial_chartDeTurckVFComp (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' g_bg x j k hy hs₀
    exact hGr.mul hW
  have htotal := (hT1.add hT2).add hT3
  refine htotal.congr_deriv ?_
  rw [lieDeTurckChartSlope, lieDeTurckSlopeExprRaw]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem deriv_metricPerturbationPath_chartLieDeTurckComp_eq_chartSlope (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s : ℝ =>
        chartLieDeTurckComp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg x i j
          (extChartAt I x x)) s₀ =
      lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j s₀
        (extChartAt I x x) := by
  have hmem : s₀ ∈ metricPerturbationPathDomain δ δ' :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt ⟨hs₀.1.le, hs₀.2.le⟩
  have hy : (extChartAt I x x) ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x (mem_extChartAt_target x)
  exact (hasDerivAt_metricPerturbationPath_chartLieDeTurckComp_chartSlope (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' g_bg x i j hy hmem).deriv

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma realizedGramDeriv_differentiableAt' (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (p q : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) :
    DifferentiableAt ℝ (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q) y := by
  have h1 : DifferentiableAt ℝ
      (chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x p q) y :=
    (((chartGramOnE_contDiffOn (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x p q).mono
      interior_subset).contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ
      (chartGramOnE (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x p q) y :=
    (((chartGramOnE_contDiffOn (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x p q).mono
      interior_subset).contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  unfold realizedGramDeriv
  exact h1.sub h2

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma partial_realizedGramDeriv_differentiableAt' (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (x : M) (m p q : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I x).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E)
        m (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q)) y := by
  have hcd : ContDiffOn ℝ ∞ (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q)
      (extChartAt I x).target := by
    unfold realizedGramDeriv
    exact (chartGramOnE_contDiffOn (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x p q).sub
      (chartGramOnE_contDiffOn (I := I)
        (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x p q)
  have hcd_int : ContDiffOn ℝ ∞ (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q)
      (interior (extChartAt I x).target) := hcd.mono interior_subset
  have hfderiv : ContDiffOn ℝ ∞
      (fderiv ℝ (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q))
      (interior (extChartAt I x).target) :=
    hcd_int.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
  have hpd : ContDiffOn ℝ ∞
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x p q))
      (interior (extChartAt I x).target) := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    exact hfderiv.clm_apply contDiffOn_const
  exact (hpd.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieDeTurckChartSlope_eq_orderSplit (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E))
    (s₀ : ℝ) {y : E} (hy : y ∈ interior (extChartAt I x).target) :
    lieDeTurckChartSlope (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' g_bg x i j s₀ y =
      chartDeTurckCorrectionPrincipalSymbolExprRaw (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j y +
        lieDeTurckOrder1Raw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j y +
        order0PartRaw (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
          (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j y := by
  rw [lieDeTurckChartSlope]
  exact lieDeTurckSlopeExprRaw_eq_orderSplit (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) g_bg x
    (realizedGramDeriv (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x) i j hy
    (fun p q => realizedGramDeriv_differentiableAt' (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      x p q hy)
    (fun m p q => partial_realizedGramDeriv_differentiableAt' (I := I) g₀ T T'
      hδ_lt hδ hδ'_lt hδ' x m p q hy)

end RicciLinearization
end DeTurck
end PDE
end DifferentialGeometry

end
