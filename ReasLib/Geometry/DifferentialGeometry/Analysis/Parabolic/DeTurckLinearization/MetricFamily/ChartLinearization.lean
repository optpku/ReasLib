/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.PartialDerivative.Coordinates
import ReasLib.Analysis.Calculus.ContDiff.Matrix
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.PrincipalSymbol
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Symbol.SecondOrderPart
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Set Function
open scoped Topology ContDiff Matrix Manifold BigOperators

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace DeTurckLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartGramOnE (I := I) (gfam r.1) α i j r.2) (0, y₀) :=
  hfam.2.2.1 i j hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless] in
private lemma symm_mem_baseSet_of_interior {α : M} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
  exact DifferentialGeometry.Tensor.Coordinates.extChartAt_symm_mem_trivializationAt_baseSet α
    (interior_subset hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (gfam p.1) α k l p.2) (0, y₀) := by
  classical
  have hGentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContDiffAt ℝ ∞
        (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (gfam p.1) α
          ((extChartAt I α).symm p.2) a b) (0, y₀) := by
    intro a b
    have := joint_contDiffAt_chartGramOnE (I := I) hfam a b hy
    simpa only [chartGramOnE_def] using this
  have hdet_ne : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (gfam (0, y₀).1) α
      ((extChartAt I α).symm (0, y₀).2)).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (gfam 0) α
      (symm_mem_baseSet_of_interior (I := I) hy))
  exact Matrix.contDiffAt_inv_entry
    (A := fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
      (I := I) (gfam p.1) α ((extChartAt I α).symm p.2)) hGentry hdet_ne k l

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_partial_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
        (fun y => chartGramOnE (I := I) (gfam r.1) α i j y) r.2) (0, y₀) :=
  DifferentialGeometry.Tensor.Coordinates.partialDeriv.contDiffAt_prod
    (joint_contDiffAt_chartGramOnE (I := I) hfam i j hy) (by simp) p

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma joint_contDiffAt_chartChristoffelBracket
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j l : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) (0, y₀) := by
  have heq : (fun r : ℝ × E => chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) =
      (fun r : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => chartGramOnE (I := I) (gfam r.1) α l j y) r.2 +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (fun y => chartGramOnE (I := I) (gfam r.1) α l i y) r.2 -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun y => chartGramOnE (I := I) (gfam r.1) α i j y) r.2) := by
    funext r; rw [chartChristoffelBracket]
  rw [heq]
  exact ((joint_contDiffAt_partial_chartGramOnE (I := I) hfam l j i hy).add
    (joint_contDiffAt_partial_chartGramOnE (I := I) hfam l i j hy)).sub
    (joint_contDiffAt_partial_chartGramOnE (I := I) hfam i j l hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartChristoffel
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffel (I := I) (gfam r.1) α i j k r.2) (0, y₀) := by
  have heq : (fun r : ℝ × E => chartChristoffel (I := I) (gfam r.1) α i j k r.2) =
      (fun r : ℝ × E => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam r.1) α k l r.2 *
          chartChristoffelBracket (I := I) (gfam r.1) α i j l r.2) := by
    funext r; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  rw [heq]
  refine contDiffAt_const.mul (ContDiffAt.sum (fun l _ => ?_))
  exact (joint_contDiffAt_chartInvGramOnE (I := I) hfam k l hy).mul
    (joint_contDiffAt_chartChristoffelBracket (I := I) hfam i j l hy)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma gfam_zero {g₀ : SmoothRiemannianMetric I M} {α : M}
    {h : ChartMetricPerturbation E} {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam) : gfam 0 = g₀ := hfam.1

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartGramOnE (I := I) (gfam s) α i j y) (h i j y) 0 :=
  hfam.2.1 i j hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_partial_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartGramOnE (I := I) (gfam s) α i j) y)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h i j) y) 0 :=
  hfam.2.2.2.1 i j p hy

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_partial2_chartGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j p q : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (chartGramOnE (I := I) (gfam s) α i j)) y)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q (h i j)) y) 0 :=
  hfam.2.2.2.2 i j p q hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartInvGramOnE (I := I) (gfam s) α k l y)
      (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α k p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q l y)) 0 := by
  have hd := hasDerivAt_chartInvGramOnE_of_entries (I := I) (g := gfam) (α := α)
    (y := fun _ => y) (t := 0) (B := fun i j => h i j y) (interior_subset hy)
    (fun i j => hasDerivAt_chartGramOnE (I := I) hfam i j hy) k l
  rwa [hfam.1] at hd

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartChristoffelBracket
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) 0 := by
  have h1 := hasDerivAt_partial_chartGramOnE (I := I) hfam l j i hy
  have h2 := hasDerivAt_partial_chartGramOnE (I := I) hfam l i j hy
  have h3 := hasDerivAt_partial_chartGramOnE (I := I) hfam i j l hy
  have hsum := (h1.add h2).sub h3
  have heq : (fun s : ℝ => chartChristoffelBracket (I := I) (gfam s) α i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (gfam s) α l j) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (gfam s) α l i) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (gfam s) α i j) y) := by
    funext s; rw [chartChristoffelBracket]
  rw [heq]; exact hsum

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartGramOnE_gfam_zero
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartGramOnE (I := I) (gfam 0) α i j y = chartGramOnE (I := I) g₀ α i j y := by
  rw [hfam.1]

def christoffelFirstOrderCorrection (g₀ : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k p y * h p q y *
          chartInvGramOnE (I := I) g₀ α q l y)) *
      chartChristoffelBracket (I := I) g₀ α i j l y

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartChristoffel
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffel (I := I) (gfam s) α i j k y)
      (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
        christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => chartChristoffel (I := I) (gfam s) α i j k y) =
      (fun s : ℝ => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α k l y * chartChristoffelBracket (I := I) (gfam s) α i j l y) := by
    funext s; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  rw [heq]
  set D : ℝ := ∑ l : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α k p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q l y)) *
        chartChristoffelBracket (I := I) g₀ α i j l y +
      chartInvGramOnE (I := I) g₀ α k l y *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y)) with hD
  have hsum_deriv : HasDerivAt
      (fun s : ℝ => ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α k l y * chartChristoffelBracket (I := I) (gfam s) α i j l y)
      D 0 := by
    rw [hD]
    refine HasDerivAt.fun_sum (fun l _ => ?_)
    have hG := hasDerivAt_chartInvGramOnE (I := I) hfam k l hy
    have hbr := hasDerivAt_chartChristoffelBracket (I := I) hfam i j l hy
    have hprod := hG.mul hbr
    have hGval : chartInvGramOnE (I := I) (gfam 0) α k l y =
        chartInvGramOnE (I := I) g₀ α k l y := by rw [hg0]
    have hbrval : chartChristoffelBracket (I := I) (gfam 0) α i j l y =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) g₀ α l j) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) g₀ α l i) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g₀ α i j) y := by
      rw [hg0, chartChristoffelBracket]
    rw [hGval, hbrval] at hprod
    refine hprod.congr_deriv ?_
    simp only [chartChristoffelBracket]
  have hfinal := hsum_deriv.const_mul (1 / 2 : ℝ)
  refine hfinal.congr_deriv ?_
  rw [chartLinearizedChristoffelPrincipal_def, christoffelFirstOrderCorrection, hD]
  rw [show (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α k l y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y) +
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α i j l y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α k p y * h p q y *
                chartInvGramOnE (I := I) g₀ α q l y)) *
            chartChristoffelBracket (I := I) g₀ α i j l y +
          chartInvGramOnE (I := I) g₀ α k l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j) y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j) y)) from by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma hasDerivAt_chartChristoffelBracketDeriv
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartChristoffelBracketDeriv (I := I) (gfam s) α m i j l y)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (h l j)) y +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (h l i)) y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (h i j)) y) 0 := by
  have h1 := hasDerivAt_partial2_chartGramOnE (I := I) hfam l j m i hy
  have h2 := hasDerivAt_partial2_chartGramOnE (I := I) hfam l i m j hy
  have h3 := hasDerivAt_partial2_chartGramOnE (I := I) hfam i j m l hy
  have hsum := (h1.add h2).sub h3
  have heq : (fun s : ℝ => chartChristoffelBracketDeriv (I := I) (gfam s) α m i j l y) =
      (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (gfam s) α l j)) y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (gfam s) α l i)) y -
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (gfam s) α i j)) y) := by
    funext s; rw [chartChristoffelBracketDeriv]
  rw [heq]; exact hsum

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartInvGramOnE
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m j p : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (gfam s) α j p) y)
      (-(∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          ((-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
                chartInvGramOnE (I := I) g₀ α j r y * h r q y *
                  chartInvGramOnE (I := I) g₀ α q a y)) *
              chartInvGramOnE (I := I) g₀ α b p y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₀ α a b) y +
            chartInvGramOnE (I := I) g₀ α j a y *
              (-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
                  chartInvGramOnE (I := I) g₀ α b r y * h r q y *
                    chartInvGramOnE (I := I) g₀ α q p y)) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₀ α a b) y +
            chartInvGramOnE (I := I) g₀ α j a y *
              chartInvGramOnE (I := I) g₀ α b p y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (h a b) y))) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (gfam s) α j p) y) =
      (fun s : ℝ => -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α j a y *
          chartInvGramOnE (I := I) (gfam s) α b p y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gfam s) α a b) y) := by
    funext s
    rw [partialDeriv_chartInvGramOnE_eq (I := I) (gfam s) α y m j p hy]
  rw [heq]
  refine HasDerivAt.neg ?_
  refine HasDerivAt.fun_sum (fun a _ => ?_)
  refine HasDerivAt.fun_sum (fun b _ => ?_)
  have hG1 := hasDerivAt_chartInvGramOnE (I := I) hfam j a hy
  have hG2 := hasDerivAt_chartInvGramOnE (I := I) hfam b p hy
  have hGd := hasDerivAt_partial_chartGramOnE (I := I) hfam a b m hy
  have hprod := (hG1.mul hG2).mul hGd
  have hG1v : chartInvGramOnE (I := I) (gfam 0) α j a y = chartInvGramOnE (I := I) g₀ α j a y := by
    rw [hg0]
  have hG2v : chartInvGramOnE (I := I) (gfam 0) α b p y = chartInvGramOnE (I := I) g₀ α b p y := by
    rw [hg0]
  have hGdv : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gfam 0) α a b) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₀ α a b) y := by rw [hg0]
  rw [hG1v, hG2v, hGdv] at hprod
  refine hprod.congr_deriv ?_
  simp only [Pi.mul_apply, hg0]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partial_chartGramOnE_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (p l b : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartGramOnE (I := I) g α l b)) y₀ := by
  have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α l b) (extChartAt I α).target :=
    chartGramOnE_contDiffOn (I := I) g α l b
  have hcd_int : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α l b)
      (interior (extChartAt I α).target) := hcd.mono interior_subset
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (chartGramOnE (I := I) g α l b))
      (interior (extChartAt I α).target) :=
    hcd_int.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
  have hpd : ContDiffOn ℝ ∞ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (chartGramOnE (I := I) g α l b))
      (interior (extChartAt I α).target) := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    exact hfderiv.clm_apply contDiffOn_const
  exact (hpd.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelFirstOrderCorrection_differentiableAt
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {i j k : Fin (Module.finrank ℝ E)} {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀ := by
  classical
  unfold christoffelFirstOrderCorrection
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul ?_ ?_
  · refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => ?_)
    refine DifferentiableAt.fun_sum (fun p _ => ?_)
    refine DifferentiableAt.mul (DifferentiableAt.mul ?_ ?_) ?_
    · exact chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k p hy
    · exact (h.differentiableAt p q y₀)
    · exact chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy
  · unfold chartChristoffelBracket
    refine DifferentiableAt.sub (DifferentiableAt.add ?_ ?_) ?_
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α i l j hy
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α j l i hy
    · exact partial_chartGramOnE_differentiableAt (I := I) g₀ α l i j hy

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartChristoffel
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (m i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (fun y => chartChristoffel (I := I) (gfam s) α i j k y) y₀)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) y₀ +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀) 0 := by
  classical
  have hderiv_eq : (fun y => deriv (fun s : ℝ =>
        chartChristoffel (I := I) (gfam s) α i j k y) 0) =ᶠ[nhds y₀]
      (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
        christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact (hasDerivAt_chartChristoffel (I := I) hfam i j k hy').deriv
  have hcomm := DifferentialGeometry.Tensor.Coordinates.partialDeriv.time_commute
    (fun p : ℝ × E => chartChristoffel (I := I) (gfam p.1) α i j k p.2) m 0 y₀
    (joint_contDiffAt_chartChristoffel (I := I) hfam i j k hy)
  have hrhs : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (fun y => deriv (fun s : ℝ => chartChristoffel (I := I) (gfam s) α i j k y) 0) y₀ =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) y₀ +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) y₀ := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [Filter.EventuallyEq.fderiv_eq hderiv_eq]
    rw [show (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y +
          christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) =
        (fun y => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j k y) +
          (fun y => christoffelFirstOrderCorrection (I := I) g₀ α h i j k y) from rfl]
    rw [fderiv_add]
    · rfl
    · exact (chartLinearizedChristoffelPrincipal_differentiableAt (I := I) g₀ α h i j k hy)
    · exact christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy
  rw [hrhs] at hcomm
  exact hcomm

def ricciDerivFirstOrderRemainder (g₀ : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y)) +
    (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
      (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
          chartChristoffel (I := I) g₀ α i k m y +
        chartChristoffel (I := I) g₀ α j m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
        ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
          chartChristoffel (I := I) g₀ α i j m y +
        chartChristoffel (I := I) g₀ α k m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i j m y))))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_differentiableAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun y => chartChristoffel (I := I) g α i j k y) y₀ := by
  classical
  have heq : (fun y => chartChristoffel (I := I) g α i j k y) =
      (fun y => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α k l y * chartChristoffelBracket (I := I) g α i j l y) := by
    funext y; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  rw [heq]
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum (fun l _ => ?_)
  refine DifferentiableAt.mul (chartInvGramOnE_differentiableAt_interior (I := I) g α k l hy) ?_
  unfold chartChristoffelBracket
  exact ((partial_chartGramOnE_differentiableAt (I := I) g α i l j hy).add
    (partial_chartGramOnE_differentiableAt (I := I) g α j l i hy)).sub
    (partial_chartGramOnE_differentiableAt (I := I) g α l i j hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartRicciTensor
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartRicciTensor (I := I) (gfam s) α i k y)
      (chartRicciSecondOrderPart (I := I) g₀ α h i k y +
        ricciDerivFirstOrderRemainder (I := I) g₀ α h i k y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have hSO : HasDerivAt
      (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y)
      (chartRicciSecondOrderPart (I := I) g₀ α h i k y +
        (∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y))) 0 := by
    have heq : (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y) =
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' => chartChristoffel (I := I) (gfam s) α i k j y') y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (fun y' => chartChristoffel (I := I) (gfam s) α i j j y') y)) := by
      funext s; rw [chartRicciSecondOrderTerm]
    rw [heq]
    have hdsum : HasDerivAt
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' => chartChristoffel (I := I) (gfam s) α i k j y') y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
              (fun y' => chartChristoffel (I := I) (gfam s) α i j j y') y))
        (∑ j : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun y' => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k j y') y +
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y) -
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (fun y' => chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j j y') y +
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y))) 0 := by
      refine HasDerivAt.fun_sum (fun j _ => ?_)
      exact (hasDerivAt_partial_chartChristoffel (I := I) hfam j i k j hy).sub
        (hasDerivAt_partial_chartChristoffel (I := I) hfam k i j j hy)
    refine hdsum.congr_deriv ?_
    rw [chartRicciSecondOrderPart_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  have hFO : HasDerivAt
      (fun s : ℝ => chartRicciFirstOrderTerm (I := I) (gfam s) α i k y)
      (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
        (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
              christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
            chartChristoffel (I := I) g₀ α i k m y +
          chartChristoffel (I := I) g₀ α j m j y *
            (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
              christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
          ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
              christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
            chartChristoffel (I := I) g₀ α i j m y +
          chartChristoffel (I := I) g₀ α k m j y *
            (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
              christoffelFirstOrderCorrection (I := I) g₀ α h i j m y)))) 0 := by
    have heq : (fun s : ℝ => chartRicciFirstOrderTerm (I := I) (gfam s) α i k y) =
        (fun s : ℝ => ∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
          (chartChristoffel (I := I) (gfam s) α j m j y *
              chartChristoffel (I := I) (gfam s) α i k m y -
            chartChristoffel (I := I) (gfam s) α k m j y *
              chartChristoffel (I := I) (gfam s) α i j m y)) := by
      funext s; rw [chartRicciFirstOrderTerm]
    rw [heq]
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    refine HasDerivAt.fun_sum (fun m _ => ?_)
    have hΓ1 := hasDerivAt_chartChristoffel (I := I) hfam j m j hy
    have hΓ2 := hasDerivAt_chartChristoffel (I := I) hfam i k m hy
    have hΓ3 := hasDerivAt_chartChristoffel (I := I) hfam k m j hy
    have hΓ4 := hasDerivAt_chartChristoffel (I := I) hfam i j m hy
    have hp1 := (hΓ1.mul hΓ2)
    have hp2 := (hΓ3.mul hΓ4)
    have hsub := hp1.sub hp2
    rw [show chartChristoffel (I := I) (gfam 0) α j m j y =
          chartChristoffel (I := I) g₀ α j m j y from by rw [hg0],
      show chartChristoffel (I := I) (gfam 0) α i k m y =
          chartChristoffel (I := I) g₀ α i k m y from by rw [hg0],
      show chartChristoffel (I := I) (gfam 0) α k m j y =
          chartChristoffel (I := I) g₀ α k m j y from by rw [hg0],
      show chartChristoffel (I := I) (gfam 0) α i j m y =
          chartChristoffel (I := I) g₀ α i j m y from by rw [hg0]] at hsub
    refine hsub.congr_deriv ?_
    ring
  have htotal := hSO.add hFO
  have heq : (fun s : ℝ => chartRicciTensor (I := I) (gfam s) α i k y) =
      (fun s : ℝ => chartRicciSecondOrderTerm (I := I) (gfam s) α i k y +
        chartRicciFirstOrderTerm (I := I) (gfam s) α i k y) := by
    funext s; rw [chartRicciTensor_eq_secondOrder_add_firstOrder]
  rw [heq]
  refine htotal.congr_deriv ?_
  rw [ricciDerivFirstOrderRemainder]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_const_s_chartChristoffel
    (g_bg : SmoothRiemannianMetric I M) (α : M)
    (a b k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartChristoffel (I := I) g_bg α a b k r.2) (0, y₀) := by
  classical
  have hcd : ContDiffOn ℝ ∞ (fun y => chartChristoffel (I := I) g_bg α a b k y)
      (interior (extChartAt I α).target) := by
    have heq : (fun y => chartChristoffel (I := I) g_bg α a b k y) =
        (fun y => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g_bg α k l y * chartChristoffelBracket (I := I) g_bg α a b l y) := by
      funext y; rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
    rw [heq]
    refine contDiffOn_const.mul (ContDiffOn.sum (fun l _ => ?_))
    refine ContDiffOn.mul ((chartInvGramOnE_contDiffOn (I := I) g_bg α k l).mono interior_subset) ?_
    unfold chartChristoffelBracket
    have hp : ∀ p₁ p₂ p₃ : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p₁ (chartGramOnE (I := I) g_bg α p₂ p₃))
          (interior (extChartAt I α).target) := by
      intro p₁ p₂ p₃
      have hcdg : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g_bg α p₂ p₃)
          (interior (extChartAt I α).target) :=
        (chartGramOnE_contDiffOn (I := I) g_bg α p₂ p₃).mono interior_subset
      have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (chartGramOnE (I := I) g_bg α p₂ p₃))
          (interior (extChartAt I α).target) :=
        hcdg.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      exact hfderiv.clm_apply contDiffOn_const
    exact ((hp a l b).add (hp b l a)).sub (hp l a b)
  have hcdat : ContDiffAt ℝ ∞ (fun y => chartChristoffel (I := I) g_bg α a b k y) y₀ :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  have hcomp : (fun r : ℝ × E => chartChristoffel (I := I) g_bg α a b k r.2) =
      (fun y => chartChristoffel (I := I) g_bg α a b k y) ∘ (fun r : ℝ × E => r.2) := rfl
  rw [hcomp]
  exact hcdat.comp (0, y₀) contDiffAt_snd

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma joint_contDiffAt_chartDeTurckVFComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    ContDiffAt ℝ ∞
      (fun r : ℝ × E => chartDeTurckVFComp (I := I) (gfam r.1) g_bg α k r.2) (0, y₀) := by
  have heq : (fun r : ℝ × E => chartDeTurckVFComp (I := I) (gfam r.1) g_bg α k r.2) =
      (fun r : ℝ × E => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam r.1) α a b r.2 *
          (chartChristoffel (I := I) (gfam r.1) α a b k r.2 -
            chartChristoffel (I := I) g_bg α a b k r.2)) := by
    funext r; rw [chartDeTurckVFComp_def]
  rw [heq]
  refine ContDiffAt.sum (fun a _ => ?_)
  refine ContDiffAt.sum (fun b _ => ?_)
  refine (joint_contDiffAt_chartInvGramOnE (I := I) hfam a b hy).mul ?_
  exact (joint_contDiffAt_chartChristoffel (I := I) hfam a b k hy).sub
    (joint_contDiffAt_const_s_chartChristoffel (I := I) g_bg α a b k hy)

def deTurckVFFirstOrderCorrection (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) g₀ α a p y * h p q y *
            chartInvGramOnE (I := I) g₀ α q b y)) *
        (chartChristoffel (I := I) g₀ α a b k y -
          chartChristoffel (I := I) g_bg α a b k y) +
      chartInvGramOnE (I := I) g₀ α a b y *
        christoffelFirstOrderCorrection (I := I) g₀ α h a b k y)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_chartDeTurckVFComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y)
      (chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
        deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) =
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α a b y *
          (chartChristoffel (I := I) (gfam s) α a b k y -
            chartChristoffel (I := I) g_bg α a b k y)) := by
    funext s; rw [chartDeTurckVFComp_def]
  rw [heq]
  have hd : HasDerivAt
      (fun s : ℝ => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (gfam s) α a b y *
          (chartChristoffel (I := I) (gfam s) α a b k y -
            chartChristoffel (I := I) g_bg α a b k y))
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a p y * h p q y *
                chartInvGramOnE (I := I) g₀ α q b y)) *
            (chartChristoffel (I := I) g₀ α a b k y -
              chartChristoffel (I := I) g_bg α a b k y) +
          chartInvGramOnE (I := I) g₀ α a b y *
            (chartLinearizedChristoffelPrincipal (I := I) g₀ α h a b k y +
              christoffelFirstOrderCorrection (I := I) g₀ α h a b k y))) 0 := by
    refine HasDerivAt.fun_sum (fun a _ => ?_)
    refine HasDerivAt.fun_sum (fun b _ => ?_)
    have hG := hasDerivAt_chartInvGramOnE (I := I) hfam a b hy
    have hΓ := hasDerivAt_chartChristoffel (I := I) hfam a b k hy
    have hΓbg : HasDerivAt (fun _ : ℝ => chartChristoffel (I := I) g_bg α a b k y) 0 0 :=
      hasDerivAt_const 0 _
    have hdiff := hΓ.sub hΓbg
    have hprod := hG.mul hdiff
    refine hprod.congr_deriv ?_
    simp only [Pi.sub_apply, hg0]
    ring
  refine hd.congr_deriv ?_
  rw [chartLinearizedDeTurckVFPrincipal_def, deTurckVFFirstOrderCorrection, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma deTurckVFFirstOrderCorrection_differentiableAt
    {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {k : Fin (Module.finrank ℝ E)} {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀ := by
  classical
  unfold deTurckVFFirstOrderCorrection
  refine DifferentiableAt.fun_sum (fun a _ => ?_)
  refine DifferentiableAt.fun_sum (fun b _ => ?_)
  refine DifferentiableAt.add (DifferentiableAt.mul ?_ ?_) ?_
  · refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => ?_)
    refine DifferentiableAt.fun_sum (fun p _ => ?_)
    exact ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a p hy).mul
      (h.differentiableAt p q y₀)).mul
      (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  · exact (chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  · exact (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul
      (christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma hasDerivAt_partial_chartDeTurckVFComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (m k : Fin (Module.finrank ℝ E)) {y₀ : E}
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (fun y => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) y₀)
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) y₀ +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀) 0 := by
  classical
  have hderiv_eq : (fun y => deriv (fun s : ℝ =>
        chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) 0) =ᶠ[nhds y₀]
      (fun y => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
        deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with y hy'
    exact (hasDerivAt_chartDeTurckVFComp (I := I) hfam g_bg k hy').deriv
  have hcomm := DifferentialGeometry.Tensor.Coordinates.partialDeriv.time_commute
    (fun p : ℝ × E => chartDeTurckVFComp (I := I) (gfam p.1) g_bg α k p.2) m 0 y₀
    (joint_contDiffAt_chartDeTurckVFComp (I := I) hfam g_bg k hy)
  have hrhs : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (fun y => deriv (fun s : ℝ => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y) 0) y₀ =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) y₀ +
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) y₀ := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [Filter.EventuallyEq.fderiv_eq hderiv_eq]
    rw [show (fun y => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
          deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) =
        (fun y => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y) +
          (fun y => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) from rfl]
    rw [fderiv_add]
    · rfl
    · exact chartLinearizedDeTurckVFPrincipal_differentiableAt (I := I) g₀ α h k hy
    · exact deTurckVFFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) (g_bg := g_bg) hy
  rw [hrhs] at hcomm
  exact hcomm

def lieDerivFirstOrderRemainder (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      ((chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
            deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₀ α i j) y +
        chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h i j) y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (h k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        chartGramOnE (I := I) g₀ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) +
  (∑ k : Fin (Module.finrank ℝ E),
      (h i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        chartGramOnE (I := I) g₀ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartLieDeTurckComp
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt (fun s : ℝ => chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y)
      (chartDeTurckCorrectionSecondOrderPart (I := I) g₀ α h i j y +
        lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y) 0 := by
  classical
  have hg0 : gfam 0 = g₀ := hfam.1
  have heq : (fun s : ℝ => chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y) =
      (fun s : ℝ =>
        (∑ k : Fin (Module.finrank ℝ E),
            chartDeTurckVFComp (I := I) (gfam s) g_bg α k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) (gfam s) α i j) y)
        + (∑ k : Fin (Module.finrank ℝ E),
            chartGramOnE (I := I) (gfam s) α k j y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun y' => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
        + (∑ k : Fin (Module.finrank ℝ E),
            chartGramOnE (I := I) (gfam s) α i k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun y' => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)) := by
    funext s; rw [chartLieDeTurckComp_def]
  rw [heq]
  have hT1 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) (gfam s) g_bg α k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) (gfam s) α i j) y)
      (∑ k : Fin (Module.finrank ℝ E),
        ((chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
              deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₀ α i j) y +
          chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h i j) y)) 0 := by
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hW := hasDerivAt_chartDeTurckVFComp (I := I) hfam g_bg k hy
    have hG := hasDerivAt_partial_chartGramOnE (I := I) hfam i j k hy
    have hprod := hW.mul hG
    simp only [hg0] at hprod
    exact hprod
  have hT2 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) (gfam s) α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y' => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
      ((∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g₀ α k j y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y') y) +
        ∑ k : Fin (Module.finrank ℝ E),
          (h k j y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
            chartGramOnE (I := I) g₀ α k j y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hG := hasDerivAt_chartGramOnE (I := I) hfam k j hy
    have hW := hasDerivAt_partial_chartDeTurckVFComp (I := I) hfam g_bg i k hy
    have hprod := hG.mul hW
    simp only [hg0] at hprod
    refine hprod.congr_deriv ?_
    ring
  have hT3 : HasDerivAt
      (fun s : ℝ => ∑ k : Fin (Module.finrank ℝ E),
        chartGramOnE (I := I) (gfam s) α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (fun y' => chartDeTurckVFComp (I := I) (gfam s) g_bg α k y') y)
      ((∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g₀ α i k y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (fun y' => chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y') y) +
        ∑ k : Fin (Module.finrank ℝ E),
          (h i k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
            chartGramOnE (I := I) g₀ α i k y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) 0 := by
    rw [← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum (fun k _ => ?_)
    have hG := hasDerivAt_chartGramOnE (I := I) hfam i k hy
    have hW := hasDerivAt_partial_chartDeTurckVFComp (I := I) hfam g_bg j k hy
    have hprod := hG.mul hW
    simp only [hg0] at hprod
    refine hprod.congr_deriv ?_
    ring
  have htotal := (hT1.add hT2).add hT3
  refine htotal.congr_deriv ?_
  rw [chartDeTurckCorrectionSecondOrderPart_def, lieDerivFirstOrderRemainder]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] in
private lemma chartPushforwardFrameVec_eq_chartBasisVecFiber
    (α : M) (i : Fin (Module.finrank ℝ E)) (x : M) :
    DifferentialGeometry.PDE.RicciFlow.chartPushforwardFrameVec (I := I) α i x =
      DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma chartFComponentOnE_deTurckRicciRHS_eq
    (g_bg g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.PDE.RicciFlow.chartFComponentOnE (I := I)
        (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := I) g_bg) g α i j y =
      chartDeTurckRicciRHS (I := I) g g_bg α i j y := by
  have hy_t : y ∈ (extChartAt I α).target := interior_subset hy
  set z : M := (extChartAt I α).symm y with hz_def
  have hz_source : z ∈ (extChartAt I α).source := (extChartAt I α).map_target hy_t
  have hz_base : z ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    symm_mem_baseSet_of_interior (I := I) hy
  have hyz : extChartAt I α z = y := (extChartAt I α).right_inv hy_t
  have hz_pre : z ∈ (extChartAt I α) ⁻¹' interior ((extChartAt I α).target : Set E) := by
    simp only [Set.mem_preimage, hyz]; exact hy
  have hz_good : z ∈ DifferentialGeometry.Geometry.Connection.chartLeviCivitaGoodSet (I := I) α :=
    ⟨⟨hz_source, hz_base⟩, hz_pre⟩
  rw [DifferentialGeometry.PDE.RicciFlow.chartFComponentOnE]
  simp only [chartPushforwardFrameVec_eq_chartBasisVecFiber]
  rw [deTurckRicciRHS_chartBasisVecFiber_eq_chartDeTurckRicciRHS (I := I) g g_bg α i j hz_good,
    hyz]

def metricFamilyDeTurckRicciFirstOrderRemainder
    (g₀ g_bg : SmoothRiemannianMetric I M) (α : M)
    (h : ChartMetricPerturbation E) (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (-2 : ℝ) * ricciDerivFirstOrderRemainder (I := I) g₀ α h i j y +
    lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_chartFComponentOnE_deTurckRicciRHS
    {g₀ : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E}
    {gfam : ℝ → SmoothRiemannianMetric I M}
    (hfam : IsMetricPerturbationFamily (I := I) g₀ α h gfam)
    (g_bg : SmoothRiemannianMetric I M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    HasDerivAt
      (fun s : ℝ => DifferentialGeometry.PDE.RicciFlow.chartFComponentOnE (I := I)
        (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := I) g_bg) (gfam s) α i j y)
      (((-2 : ℝ) * chartRicciSecondOrderPart (I := I) g₀ α h i j y +
          chartDeTurckCorrectionSecondOrderPart (I := I) g₀ α h i j y) +
        metricFamilyDeTurckRicciFirstOrderRemainder (I := I) g₀ g_bg α h i j y) 0 := by
  have hcongr : (fun s : ℝ => DifferentialGeometry.PDE.RicciFlow.chartFComponentOnE (I := I)
        (DifferentialGeometry.PDE.RicciFlow.deTurckRicciRHS (I := I) g_bg) (gfam s) α i j y) =
      (fun s : ℝ => chartDeTurckRicciRHS (I := I) (gfam s) g_bg α i j y) := by
    funext s
    exact chartFComponentOnE_deTurckRicciRHS_eq (I := I) g_bg (gfam s) α i j hy
  rw [hcongr]
  have hcomp : (fun s : ℝ => chartDeTurckRicciRHS (I := I) (gfam s) g_bg α i j y) =
      (fun s : ℝ => -2 * chartRicciTensor (I := I) (gfam s) α i j y +
        chartLieDeTurckComp (I := I) (gfam s) g_bg α i j y) := by
    funext s; rw [chartDeTurckRicciRHS_def]
  rw [hcomp]
  have hR := hasDerivAt_chartRicciTensor (I := I) hfam i j hy
  have hL := hasDerivAt_chartLieDeTurckComp (I := I) hfam g_bg i j hy
  have htotal := (hR.const_mul (-2 : ℝ)).add hL
  refine htotal.congr_deriv ?_
  rw [metricFamilyDeTurckRicciFirstOrderRemainder]
  ring

section FirstOrderVanish

variable {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E} {y : E}
  (hval : ∀ a b, h a b y = 0)
  (hjet : ∀ p a b, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h a b) y = 0)

include hval hjet

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hval in
private lemma chartLinearizedChristoffelPrincipal_vanish
    (a b k : Fin (Module.finrank ℝ E)) :
    chartLinearizedChristoffelPrincipal (I := I) g₀ α h a b k y = 0 := by
  classical
  rw [chartLinearizedChristoffelPrincipal_def]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
  rw [hjet a l b, hjet b l a, hjet l a b]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hjet in
private lemma christoffelFirstOrderCorrection_vanish
    (a b k : Fin (Module.finrank ℝ E)) :
    christoffelFirstOrderCorrection (I := I) g₀ α h a b k y = 0 := by
  classical
  rw [christoffelFirstOrderCorrection]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun l _ => ?_))
  refine mul_eq_zero_of_left ?_ _
  rw [neg_eq_zero]
  refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun p _ => ?_))
  rw [hval p q]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hval in
private lemma chartLinearizedDeTurckVFPrincipal_vanish
    (k : Fin (Module.finrank ℝ E)) :
    chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y = 0 := by
  classical
  rw [chartLinearizedDeTurckVFPrincipal_def]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [chartLinearizedChristoffelPrincipal_vanish hjet a b k]; ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [I.Boundaryless] hjet in
private lemma deTurckVFFirstOrderCorrection_vanish
    (k : Fin (Module.finrank ℝ E)) :
    deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y = 0 := by
  classical
  rw [deTurckVFFirstOrderCorrection]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [christoffelFirstOrderCorrection_vanish hval a b k]
  have hc : (-(∑ q : Fin (Module.finrank ℝ E), ∑ p : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a p y * h p q y *
        chartInvGramOnE (I := I) g₀ α q b y)) = 0 := by
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun p _ => ?_))
    rw [hval p q]; ring
  rw [hc]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_invGram_h_invGram_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a b c d : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun y' => chartInvGramOnE (I := I) g₀ α a b y' * h b c y' *
        chartInvGramOnE (I := I) g₀ α c d y') y = 0 := by
  have hG1 := chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy
  have hG2 := chartInvGramOnE_differentiableAt_interior (I := I) g₀ α c d hy
  have hh := h.differentiableAt b c y
  rw [partialDeriv_mul (E := E)
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' * h b c y')
        (chartInvGramOnE (I := I) g₀ α c d) (hG1.mul hh) hG2,
    partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b) (h b c) hG1 hh]
  rw [hval b c, hjet p b c]
  ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma christoffelCorrectionCoeff_partial_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) y = 0 := by
  classical
  rw [show (fun y' => -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y')) =
      (fun y' => (-1 : ℝ) * ∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
          chartInvGramOnE (I := I) g₀ α q l y') from by funext y'; ring]
  have hdiff_summand : ∀ q r : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q l y') y :=
    fun q r => ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (h.differentiableAt r q y)).mul
      (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  rw [partialDeriv_const_mul (E := E) (-1 : ℝ) _
        (DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ =>
          hdiff_summand q r)))]
  rw [partialDeriv_sum Finset.univ _ (fun q _ => DifferentiableAt.fun_sum (fun r _ =>
    hdiff_summand q r))]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun q _ => ?_))
  rw [partialDeriv_sum Finset.univ _ (fun r _ => hdiff_summand q r)]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  exact partialDeriv_invGram_h_invGram_vanish hval hjet hy p a r q l

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_christoffelFirstOrderCorrection_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p a b k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y = 0 := by
  classical
  have hcorr_eq : (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') =
      (fun y' => (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) g₀ α k r y' * h r q y' *
              chartInvGramOnE (I := I) g₀ α q l y')) *
          chartChristoffelBracket (I := I) g₀ α a b l y') := by
    funext y'; rw [christoffelFirstOrderCorrection]
  rw [hcorr_eq]
  set C : Fin (Module.finrank ℝ E) → E → ℝ := fun l y' =>
    -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α k r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q l y') with hC
  have hC_diff : ∀ l : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (C l) y := by
    intro l
    rw [hC]
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ => ?_))
    exact ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α k r hy).mul
      (h.differentiableAt r q y)).mul
      (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q l hy)
  have hB_diff : ∀ l : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (chartChristoffelBracket (I := I) g₀ α a b l) y := by
    intro l
    unfold chartChristoffelBracket
    exact ((partial_chartGramOnE_differentiableAt (I := I) g₀ α a l b hy).add
      (partial_chartGramOnE_differentiableAt (I := I) g₀ α b l a hy)).sub
      (partial_chartGramOnE_differentiableAt (I := I) g₀ α l a b hy)
  rw [partialDeriv_const_mul (E := E) (1 / 2 : ℝ)
        (fun y' => ∑ l : Fin (Module.finrank ℝ E), C l y' * chartChristoffelBracket (I := I) g₀ α a b l y')
        (DifferentiableAt.fun_sum (fun l _ => (hC_diff l).mul (hB_diff l)))]
  refine mul_eq_zero_of_right _ ?_
  rw [partialDeriv_sum Finset.univ (fun l y' => C l y' * chartChristoffelBracket (I := I) g₀ α a b l y')
    (fun l _ => (hC_diff l).mul (hB_diff l))]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [partialDeriv_mul (E := E) (C l) (chartChristoffelBracket (I := I) g₀ α a b l) (hC_diff l) (hB_diff l)]
  have hCval : C l y = 0 := by
    rw [hC]; rw [neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
    rw [hval r q]; ring
  have hCpartial : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (C l) y = 0 := by
    rw [hC]; exact christoffelCorrectionCoeff_partial_vanish hval hjet hy p k l
  rw [hCval, hCpartial]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_deTurckVFFirstOrderCorrection_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (p k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y = 0 := by
  classical
  have hcorr_eq : (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') =
      (fun y' => ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        ((-(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
                chartInvGramOnE (I := I) g₀ α q b y')) *
            (chartChristoffel (I := I) g₀ α a b k y' -
              chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')) := by
    funext y'; rw [deTurckVFFirstOrderCorrection]
  rw [hcorr_eq]
  set C : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → E → ℝ := fun a b y' =>
    -(∑ q : Fin (Module.finrank ℝ E), ∑ r : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) g₀ α a r y' * h r q y' *
        chartInvGramOnE (I := I) g₀ α q b y') with hC
  have hC_diff : ∀ a b : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (C a b) y := by
    intro a b; rw [hC]
    refine DifferentiableAt.neg ?_
    refine DifferentiableAt.fun_sum (fun q _ => DifferentiableAt.fun_sum (fun r _ => ?_))
    exact ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a r hy).mul
      (h.differentiableAt r q y)).mul
      (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α q b hy)
  have hΓdiff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => chartChristoffel (I := I) g₀ α a b k y' -
        chartChristoffel (I := I) g_bg α a b k y') y :=
    fun a b => (chartChristoffel_differentiableAt (I := I) g₀ α a b k hy).sub
      (chartChristoffel_differentiableAt (I := I) g_bg α a b k hy)
  have hcorr_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y :=
    fun a b => christoffelFirstOrderCorrection_differentiableAt (I := I) (g₀ := g₀) hy
  have hsummand_diff : ∀ a b : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (fun y' =>
        C a b y' * (chartChristoffel (I := I) g₀ α a b k y' -
            chartChristoffel (I := I) g_bg α a b k y') +
          chartInvGramOnE (I := I) g₀ α a b y' *
            christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y :=
    fun a b => ((hC_diff a b).mul (hΓdiff a b)).add
      ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul (hcorr_diff a b))
  rw [partialDeriv_sum Finset.univ _ (fun a _ => DifferentiableAt.fun_sum (fun b _ =>
    hsummand_diff a b))]
  refine Finset.sum_eq_zero (fun a _ => ?_)
  rw [partialDeriv_sum Finset.univ _ (fun b _ => hsummand_diff a b)]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [partialDeriv_add (E := E)
        (fun y' => C a b y' * (chartChristoffel (I := I) g₀ α a b k y' -
          chartChristoffel (I := I) g_bg α a b k y'))
        (fun y' => chartInvGramOnE (I := I) g₀ α a b y' *
          christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')
        ((hC_diff a b).mul (hΓdiff a b))
        ((chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy).mul (hcorr_diff a b))]
  rw [partialDeriv_mul (E := E) (C a b)
    (fun y' => chartChristoffel (I := I) g₀ α a b k y' -
      chartChristoffel (I := I) g_bg α a b k y') (hC_diff a b) (hΓdiff a b)]
  rw [partialDeriv_mul (E := E) (chartInvGramOnE (I := I) g₀ α a b)
    (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y')
    (chartInvGramOnE_differentiableAt_interior (I := I) g₀ α a b hy) (hcorr_diff a b)]
  have hCval : C a b y = 0 := by
    rw [hC, neg_eq_zero]
    refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun r _ => ?_))
    rw [hval r q]; ring
  have hCpartial : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (C a b) y = 0 := by
    rw [hC]; exact christoffelCorrectionCoeff_partial_vanish hval hjet hy p a b
  have hcorrval : christoffelFirstOrderCorrection (I := I) g₀ α h a b k y = 0 :=
    christoffelFirstOrderCorrection_vanish hval a b k
  have hcorrpartial : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p
      (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h a b k y') y = 0 :=
    partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy p a b k
  rw [hCval, hCpartial, hcorrval, hcorrpartial]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciDerivFirstOrderRemainder_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (i k : Fin (Module.finrank ℝ E)) :
    ricciDerivFirstOrderRemainder (I := I) g₀ α h i k y = 0 := by
  classical
  rw [ricciDerivFirstOrderRemainder]
  have h1 : (∑ j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i k j y') y -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (fun y' => christoffelFirstOrderCorrection (I := I) g₀ α h i j j y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy j i k j,
      partialDeriv_christoffelFirstOrderCorrection_vanish hval hjet hy k i j j]
    ring
  have h2 : (∑ j : Fin (Module.finrank ℝ E), ∑ m : Fin (Module.finrank ℝ E),
      (((chartLinearizedChristoffelPrincipal (I := I) g₀ α h j m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h j m j y) *
          chartChristoffel (I := I) g₀ α i k m y +
        chartChristoffel (I := I) g₀ α j m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i k m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i k m y)) -
        ((chartLinearizedChristoffelPrincipal (I := I) g₀ α h k m j y +
            christoffelFirstOrderCorrection (I := I) g₀ α h k m j y) *
          chartChristoffel (I := I) g₀ α i j m y +
        chartChristoffel (I := I) g₀ α k m j y *
          (chartLinearizedChristoffelPrincipal (I := I) g₀ α h i j m y +
            christoffelFirstOrderCorrection (I := I) g₀ α h i j m y)))) = 0 := by
    refine Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun m _ => ?_))
    rw [chartLinearizedChristoffelPrincipal_vanish hjet j m j,
      christoffelFirstOrderCorrection_vanish hval j m j,
      chartLinearizedChristoffelPrincipal_vanish hjet i k m,
      christoffelFirstOrderCorrection_vanish hval i k m,
      chartLinearizedChristoffelPrincipal_vanish hjet k m j,
      christoffelFirstOrderCorrection_vanish hval k m j,
      chartLinearizedChristoffelPrincipal_vanish hjet i j m,
      christoffelFirstOrderCorrection_vanish hval i j m]
    ring
  rw [h1, h2]; ring

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lieDerivFirstOrderRemainder_vanish
    (hy : y ∈ interior (extChartAt I α).target)
    (i j : Fin (Module.finrank ℝ E)) :
    lieDerivFirstOrderRemainder (I := I) g₀ g_bg α h i j y = 0 := by
  classical
  rw [lieDerivFirstOrderRemainder]
  have h1 : (∑ k : Fin (Module.finrank ℝ E),
      ((chartLinearizedDeTurckVFPrincipal (I := I) g₀ α h k y +
            deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) g₀ α i j) y +
        chartDeTurckVFComp (I := I) g₀ g_bg α k y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (h i j) y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [chartLinearizedDeTurckVFPrincipal_vanish hjet k,
      deTurckVFFirstOrderCorrection_vanish hval k, hjet k i j]
    ring
  have h2 : (∑ k : Fin (Module.finrank ℝ E),
      (h k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        chartGramOnE (I := I) g₀ α k j y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hval k j, partialDeriv_deTurckVFFirstOrderCorrection_vanish hval hjet hy i k]
    ring
  have h3 : (∑ k : Fin (Module.finrank ℝ E),
      (h i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (fun y' => chartDeTurckVFComp (I := I) g₀ g_bg α k y') y +
        chartGramOnE (I := I) g₀ α i k y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
            (fun y' => deTurckVFFirstOrderCorrection (I := I) g₀ g_bg α h k y') y)) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [hval i k, partialDeriv_deTurckVFFirstOrderCorrection_vanish hval hjet hy j k]
    ring
  rw [h1, h2, h3]; ring

end FirstOrderVanish

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem metricFamilyDeTurckRicciFirstOrderRemainder_vanish
    {g₀ g_bg : SmoothRiemannianMetric I M} {α : M} {h : ChartMetricPerturbation E} {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hval : ∀ a b, h a b y = 0)
    (hjet : ∀ p a b, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) p (h a b) y = 0)
    (i j : Fin (Module.finrank ℝ E)) :
    metricFamilyDeTurckRicciFirstOrderRemainder (I := I) g₀ g_bg α h i j y = 0 := by
  rw [metricFamilyDeTurckRicciFirstOrderRemainder,
    ricciDerivFirstOrderRemainder_vanish hval hjet hy i j,
    lieDerivFirstOrderRemainder_vanish hval hjet hy i j]
  ring

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry

end
