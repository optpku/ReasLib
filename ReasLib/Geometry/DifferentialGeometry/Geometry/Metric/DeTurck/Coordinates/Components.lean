/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck
namespace DeTurckLinearization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def chartDeTurckVFComp (g g' : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    chartInvGramOnE (I := I) g α a b y *
      (chartChristoffel (I := I) g α a b k y -
        chartChristoffel (I := I) g' α a b k y)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
@[simp] lemma chartDeTurckVFComp_def
    (g g' : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckVFComp (I := I) g g' α k y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g α a b y *
          (chartChristoffel (I := I) g α a b k y -
            chartChristoffel (I := I) g' α a b k y) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartDeTurckVFComp_self
    (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) :
    chartDeTurckVFComp (I := I) g g α k y = 0 := by
  simp [chartDeTurckVFComp]

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_contDiffOn_interior
    (g g' : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartDeTurckVFComp (I := I) g g' α k)
      (interior (extChartAt I α).target) := by
  unfold chartDeTurckVFComp
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    ((chartInvGramOnE_contDiffOn g α a b).mono interior_subset).mul
      ((chartChristoffel_contDiffOn_interior g α a b k).sub
        (chartChristoffel_contDiffOn_interior g' α a b k))

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_differentiableOn_interior
    (g g' : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) :
    DifferentiableOn ℝ (chartDeTurckVFComp (I := I) g g' α k)
      (interior (extChartAt I α).target) :=
  (chartDeTurckVFComp_contDiffOn_interior (I := I) g g' α k).differentiableOn
    (by simp)

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_differentiableAt_interior
    (g g' : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartDeTurckVFComp (I := I) g g' α k) y := by
  exact (chartDeTurckVFComp_differentiableOn_interior g g' α k).differentiableAt
    (isOpen_interior.mem_nhds hy)

end DeTurckLinearization
end DeTurck
end PDE
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem partialDeriv_chartDeTurckVFComp_eq
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    partialDeriv m (chartDeTurckVFComp (I := I) g g_bg α k) y =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (partialDeriv m (chartInvGramOnE (I := I) g α a b) y *
            (chartChristoffel (I := I) g α a b k y -
              chartChristoffel (I := I) g_bg α a b k y)
          + chartInvGramOnE (I := I) g α a b y *
            (partialDeriv m (chartChristoffel (I := I) g α a b k) y -
              partialDeriv m (chartChristoffel (I := I) g_bg α a b k) y)) := by
  have hΓ (G : SmoothRiemannianMetric I M) (a b) :=
    ((chartChristoffel_contDiffOn_interior G α a b k).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  let A a b z := chartInvGramOnE g α a b z *
    (chartChristoffel g α a b k z - chartChristoffel g_bg α a b k z)
  have hA (a b) : DifferentiableAt ℝ (A a b) y :=
    (chartInvGramOnE_differentiableAt_interior g α a b hy).mul ((hΓ g a b).fun_sub (hΓ g_bg a b))
  unfold chartDeTurckVFComp
  rw [partialDeriv.sum (u := fun a z => ∑ b, A a b z) m
    (fun a _ => DifferentiableAt.fun_sum fun b _ => hA a b)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [partialDeriv.sum (u := A a) m (fun b _ => hA a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold A
  rw [partialDeriv.mul m (chartInvGramOnE_differentiableAt_interior g α a b hy)
    ((hΓ g a b).fun_sub (hΓ g_bg a b))]
  rw [partialDeriv.sub m (hΓ g a b) (hΓ g_bg a b)]

def chartLieDeTurckComp (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      chartDeTurckVFComp (I := I) g g_bg α k y *
        partialDeriv k (chartGramOnE (I := I) g α i j) y)
  + (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α k j y *
        partialDeriv i (chartDeTurckVFComp (I := I) g g_bg α k) y)
  + (∑ k : Fin (Module.finrank ℝ E),
      chartGramOnE (I := I) g α i k y *
        partialDeriv j (chartDeTurckVFComp (I := I) g g_bg α k) y)

@[simp] lemma chartLieDeTurckComp_def
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartLieDeTurckComp (I := I) g g_bg α i j y =
      (∑ k : Fin (Module.finrank ℝ E),
          chartDeTurckVFComp (I := I) g g_bg α k y *
            partialDeriv k (chartGramOnE (I := I) g α i j) y)
      + (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α k j y *
            partialDeriv i (chartDeTurckVFComp (I := I) g g_bg α k) y)
      + (∑ k : Fin (Module.finrank ℝ E),
          chartGramOnE (I := I) g α i k y *
            partialDeriv j (chartDeTurckVFComp (I := I) g g_bg α k) y) := rfl

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
