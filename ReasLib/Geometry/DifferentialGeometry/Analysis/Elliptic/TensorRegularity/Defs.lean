/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Pushforward
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def euclidPartial (i : Fin (Module.finrank ℝ E))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  fderiv ℝ u y (EuclideanSpace.single i 1)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
@[simp] lemma euclidPartial_def (i : Fin (Module.finrank ℝ E))
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    euclidPartial (E := E) i u y = fderiv ℝ u y (EuclideanSpace.single i 1) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_contDiffOn_chartTarget
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (euclidPartial (E := E) l u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  exact (hu.fderiv_of_isOpen (chartTargetEuclid_isOpen (I := I) α)
    (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiffOn_const

def chartInvGramEuclid (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartInvGramOnE (I := I) g α k l (toEuclidean.symm y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartInvGramEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartInvGramEuclid (I := I) g α k l y =
      chartInvGramOnE (I := I) g α k l (toEuclidean.symm y) := rfl

def chartChristoffelEuclid (g : SmoothRiemannianMetric I M) (α : M)
    (k l m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y => chartChristoffel (I := I) g α k l m (toEuclidean.symm y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartChristoffelEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l m : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    chartChristoffelEuclid (I := I) g α k l m y =
      chartChristoffel (I := I) g α k l m (toEuclidean.symm y) := rfl

def weightedInvGramEuclid (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    chartDensityOnE (I := I) g α (toEuclidean.symm y) *
      chartInvGramEuclid (I := I) g α k l y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma weightedInvGramEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    weightedInvGramEuclid (I := I) g α k l y =
      chartDensityOnE (I := I) g α (toEuclidean.symm y) *
        chartInvGramEuclid (I := I) g α k l y := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma toEuclidean_symm_mem_extChartAt_target
    {α : M} {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (toEuclidean.symm y : E) ∈ (extChartAt I α).target := by
  classical
  obtain ⟨z, hz_mem, hz_eq⟩ := hy
  have hzy : (toEuclidean.symm y : E) = z := by
    rw [← hz_eq]
    exact toEuclidean.symm_apply_apply z
  rw [hzy]
  exact hz_mem

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma extChartAt_target_eq_interior (α : M) :
    (extChartAt I α).target = interior ((extChartAt I α).target : Set E) :=
  (isOpen_extChartAt_target (I := I) α).interior_eq.symm

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartInvGramEuclid (I := I) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hE : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α k l)
      (extChartAt I α).target := chartInvGramOnE_contDiffOn (I := I) g α k l
  have hcomp :
      ContDiffOn ℝ ∞
        (chartInvGramOnE (I := I) g α k l ∘
          (toEuclidean.symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
        (chartTargetEuclid (I := I) (M := M) α) := by
    refine hE.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      exact toEuclidean_symm_mem_extChartAt_target (I := I) (M := M) hy
  exact hcomp

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartChristoffelEuclid (I := I) g α k l m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hE_int : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α k l m)
      (interior ((extChartAt I α).target : Set E)) :=
    chartChristoffel_contDiffOn_interior (I := I) g α k l m
  have hE : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α k l m)
      (extChartAt I α).target := by
    rw [extChartAt_target_eq_interior (I := I) α]
    exact hE_int
  have hcomp :
      ContDiffOn ℝ ∞
        (chartChristoffel (I := I) g α k l m ∘
          (toEuclidean.symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
        (chartTargetEuclid (I := I) (M := M) α) := by
    refine hE.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      exact toEuclidean_symm_mem_extChartAt_target (I := I) (M := M) hy
  exact hcomp

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem weightedInvGramEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (weightedInvGramEuclid (I := I) g α k l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hdensity : ContDiffOn ℝ ∞
      (chartDensityOnE (I := I) g α ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine (chartDensityOnE_contDiffOn (I := I) g α).comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      exact toEuclidean_symm_mem_extChartAt_target (I := I) (M := M) hy
  rw [show weightedInvGramEuclid (I := I) g α k l =
      fun y => (chartDensityOnE (I := I) g α ∘
          (toEuclidean.symm :
            EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E)) y *
        chartInvGramEuclid (I := I) g α k l y from rfl]
  exact hdensity.mul (chartInvGramEuclid_contDiffOn (I := I) (M := M) g α k l)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_contDiff
    {v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hv : ContDiff ℝ ∞ v) (l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (euclidPartial (E := E) l v) := by
  exact (hv.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComp_euclidPartial_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (euclidPartial (E := E) i
      (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx)) :=
  euclidPartial_contDiff (E := E)
    (tensorChartComp_contDiff (I := I) (M := M) g r s T α Idx Jdx) i

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComp_euclidPartial_partial_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞ (euclidPartial (E := E) k
      (euclidPartial (E := E) l
        (tensorChartComp (I := I) (M := M) g r s T α Idx Jdx))) :=
  euclidPartial_contDiff (E := E)
    (tensorChartComp_euclidPartial_contDiff (I := I) (M := M) g r s T α Idx Jdx l) k

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
