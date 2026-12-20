/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Topology.Instances.Matrix
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.PartialDerivative.Coordinates
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula


noncomputable section

open DifferentialGeometry.Integral.DivergenceTheorem
open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection

section Parameters

variable {P : Type*} [TopologicalSpace P] {S : Set P}
  {g : P → SmoothRiemannianMetric I M} {α : M} {y : P → E}

omit [NeZero (Module.finrank ℝ E)] in
/-- Inversion along a varying chart point only needs continuity of the entries. -/
lemma chartInvGramOnE_continuousOn_of_entries
    (hbase : ∀ p ∈ S, (extChartAt I α).symm (y p) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (h : ∀ i j, ContinuousOn (fun p => chartGramOnE (I := I) (g p) α i j (y p)) S)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartInvGramOnE (I := I) (g p) α i j (y p)) S := by
  have hA := continuousOn_matrix
    (A := fun p => chartGramMatrix (I := I) (g p) α ((extChartAt I α).symm (y p))) h
  exact (hA.matrix_inv fun p hp => (chartGramMatrix_det_pos (g p) α (hbase p hp)).ne').matrix_elem i j

omit [NeZero (Module.finrank ℝ E)] in
lemma chartChristoffel_continuousOn_of_entries
    (hbase : ∀ p ∈ S, (extChartAt I α).symm (y p) ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (h : ∀ i j, ContinuousOn (fun p => chartGramOnE (I := I) (g p) α i j (y p)) S)
    (hd : ∀ l i j, ContinuousOn (fun p => partialDeriv l (chartGramOnE (I := I) (g p) α i j) (y p)) S)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartChristoffel (I := I) (g p) α i j k (y p)) S := by
  simp_rw [chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
  exact (chartInvGramOnE_continuousOn_of_entries hbase h k l).mul
    (((hd i l j).add (hd j l i)).sub (hd l i j))

end Parameters

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_scalarOnE_contDiffOn_interior
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (partialDeriv j (scalarOnE (I := I) α f))
      (interior (extChartAt I α).target) := by
  exact partialDeriv.contDiffOn_interior (scalarOnE_contDiffOn (I := I) α hf) j

omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α i j) (extChartAt I α).target := by
  exact Tensor.Coordinates.contDiffOn_comp_extChartAt_symm α
    (chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j)

omit [NeZero (Module.finrank ℝ E)] in
lemma gradChartCoeffOnE_contDiffOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (gradChartCoeffOnE (I := I) g α f i)
      (interior (extChartAt I α).target) := by
  exact ContDiffOn.sum fun j _ =>
    ((chartInvGramOnE_contDiffOn g α i j).mono interior_subset).mul
      (partialDeriv_scalarOnE_contDiffOn_interior (I := I) α hf j)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_gradChartCoeffOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (k i : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    partialDeriv k (gradChartCoeffOnE (I := I) g α f i) y =
      ∑ j : Fin (Module.finrank ℝ E),
        (partialDeriv k (chartInvGramOnE (I := I) g α i j) y *
            partialDeriv j (scalarOnE (I := I) α f) y +
          chartInvGramOnE (I := I) g α i j y *
            chartIteratedPartialDeriv (I := I) α f k j y) := by
  have hi (j) := ((chartInvGramOnE_contDiffOn g α i j).contDiffAt
    (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)
  have hd (j) := ((partialDeriv_scalarOnE_contDiffOn_interior (I := I) α hf j).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  unfold gradChartCoeffOnE
  refine (partialDeriv.sum (s := Finset.univ) k (fun j _ => (hi j).mul (hd j))).trans ?_
  exact Finset.sum_congr rfl fun j _ => partialDeriv.mul k (hi j) (hd j)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_gradChartCoeffOnE_expand
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (i : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    partialDeriv i
        (gradChartCoeffOnE (I := I) g α f i) y =
      ∑ j : Fin (Module.finrank ℝ E),
        (partialDeriv i
            (chartInvGramOnE (I := I) g α i j) y *
            partialDeriv j
              (scalarOnE (I := I) α f) y +
          chartInvGramOnE (I := I) g α i j y *
            chartIteratedPartialDeriv (I := I) α f i j y) :=
  partialDeriv_gradChartCoeffOnE (I := I) g α hf i i hy

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_contDiffOn_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartChristoffel (I := I) g α i j k)
      (interior (extChartAt I α).target) := by
  have hd (m a b) := partialDeriv.contDiffOn_interior (chartGramOnE_contDiffOn g α a b) m
  simp_rw [funext (chartChristoffel_eq_sum_invGramOnE_chartChristoffelBracket g α i j k)]
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact ((chartInvGramOnE_contDiffOn g α k l).mono interior_subset).mul
    (((hd i l j).add (hd j l i)).sub (hd l i j))

omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α i j) y := by
  exact ((chartInvGramOnE_contDiffOn g α i j).contDiffAt
    (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartDensityOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartDensityOnE (I := I) g α) y := by
  exact ((chartDensityOnE_contDiffOn g α).contDiffAt
    (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma partialDeriv_chartGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (j a b : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (partialDeriv j (chartGramOnE (I := I) g α a b)) y := by
  exact ((partialDeriv.contDiffOn_interior (chartGramOnE_contDiffOn g α a b) j).contDiffAt
    (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

end Operator
end Geometry
end DifferentialGeometry
