/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.LinearAlgebra.Matrix.MulVec
import ReasLib.Geometry.Manifold.ContMDiff.Matrix
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Coordinates.Frame.Chart
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

export DifferentialGeometry (SmoothRiemannianMetric)

def chartGramMatrix (g : SmoothRiemannianMetric I M) (x₀ : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    g.inner x
      (chartBasisVecFiber (I := I) x₀ i x)
      (chartBasisVecFiber (I := I) x₀ j x)

@[simp] lemma chartGramMatrix_apply
    (g : SmoothRiemannianMetric I M) (x₀ : M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix g x₀ x i j =
      g.inner x
        (chartBasisVecFiber (I := I) x₀ i x)
        (chartBasisVecFiber (I := I) x₀ j x) := rfl

lemma chartGramMatrix_symm (g : SmoothRiemannianMetric I M) (α x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    chartGramMatrix g α x i j = chartGramMatrix g α x j i :=
  g.symm x _ _

lemma inner_centeredChartTangentBasis (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner x (centeredChartTangentBasis (I := I) x i)
        (centeredChartTangentBasis (I := I) x j) = chartGramMatrix g x x i j := by
  rw [chartGramMatrix_apply, chartBasisVecFiber_center, chartBasisVecFiber_center]

lemma chartGramMatrix_isHermitian
    (g : SmoothRiemannianMetric I M) (x₀ : M) (x : M) :
    (chartGramMatrix g x₀ x).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  show star (chartGramMatrix g x₀ x j i) = chartGramMatrix g x₀ x i j
  rw [star_trivial, chartGramMatrix_symm]

/-- Evaluate the metric on two arbitrary linear combinations of the chart frame. -/
lemma chartGramMatrix_bilinear
    (g : SmoothRiemannianMetric I M) (x₀ x : M)
    (c d : Fin (Module.finrank ℝ E) → ℝ) :
    c ⬝ᵥ (chartGramMatrix g x₀ x) *ᵥ d =
      g.inner x
        (∑ i, c i • chartBasisVecFiber (I := I) x₀ i x)
        (∑ j, d j • chartBasisVecFiber (I := I) x₀ j x) :=
  Matrix.dotProduct_mulVec_of_bilinear (g.inner x).toLinearMap₁₂
    (fun i => chartBasisVecFiber (I := I) x₀ i x)
    (fun i => chartBasisVecFiber (I := I) x₀ i x) c d

lemma chartGramMatrix_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M) (x₀ : M) (x : M)
    (c : Fin (Module.finrank ℝ E) → ℝ) :
    star c ⬝ᵥ (chartGramMatrix g x₀ x) *ᵥ c =
      g.inner x
        (∑ i, c i • chartBasisVecFiber (I := I) x₀ i x)
        (∑ j, c j • chartBasisVecFiber (I := I) x₀ j x) := by
  rw [star_trivial]
  exact chartGramMatrix_bilinear g x₀ x c c

lemma chartGramMatrix_posDef
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (chartGramMatrix g x₀ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (chartGramMatrix_isHermitian (I := I) g x₀ x) ?_
  intro c hc
  set w : TangentSpace I x :=
    ∑ i, c i • chartBasisVecFiber (I := I) x₀ i x with hw_def
  have heq := chartGramMatrix_dotProduct_mulVec (I := I) g x₀ x c
  rw [heq]
  have hwnz : w ≠ 0 := by
    intro hw0
    have hli := chartBasisFamily_linearIndependent (I := I) x₀ hx
    rw [Fintype.linearIndependent_iff] at hli
    have : c = 0 := funext (hli c hw0)
    exact hc this
  exact g.pos x w hwnz

lemma chartGramMatrix_det_pos
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    0 < (chartGramMatrix g x₀ x).det :=
  (chartGramMatrix_posDef (I := I) g x₀ hx).det_pos

/-- Pairing a smooth vector field with a chart basis vector gives a smooth component
of its metric dual on the chart. -/
lemma inner_chartBasisVec_contMDiffOn (g : SmoothRiemannianMetric I M)
    (Y : ∀ b : M, TangentSpace I b) (γ : M) (j : Fin (Module.finrank ℝ E))
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (TotalSpace.mk' E b (Y b) : TangentBundle I M))
      (trivializationAt E (TangentSpace I) γ).baseSet) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => g.inner b (Y b) (chartBasisVecFiber (I := I) γ j b))
      (trivializationAt E (TangentSpace I) γ).baseSet := by
  have h : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => (⟨b, g.inner b (Y b) (chartBasisVecFiber (I := I) γ j b)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ)))
      (trivializationAt E (TangentSpace I) γ).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id)
      g.contMDiff.contMDiffOn hY (chartBasisVec_contMDiffOn (I := I) γ j)
  intro b hb
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (h b hb)).2

lemma chartGramMatrix_entry_contMDiffOn
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => chartGramMatrix g x₀ x i j)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
  inner_chartBasisVec_contMDiffOn g (chartBasisVecFiber (I := I) x₀ i) x₀ j
    (chartBasisVec_contMDiffOn (I := I) x₀ i)

lemma chartGramMatrix_entry_continuousOn_source
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun y : M => chartGramMatrix g α y i j) (chartAt H α).source := by
  simpa only [trivializationAt_baseSet_eq_chartAt_source] using
    (chartGramMatrix_entry_contMDiffOn (I := I) g α i j).continuousOn

private lemma chartGramMatrix_pair_entry_contMDiffOn
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => chartGramMatrix g x₀ x ij.1 ij.2)
      (trivializationAt E (TangentSpace I) x₀).baseSet :=
  chartGramMatrix_entry_contMDiffOn (I := I) g x₀ ij.1 ij.2

lemma chartGramMatrix_det_contMDiffOn
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x => (chartGramMatrix g x₀ x).det)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  exact Matrix.contMDiffOn_det (A := chartGramMatrix (I := I) g x₀)
    (chartGramMatrix_entry_contMDiffOn (I := I) g x₀)

end DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramMatrix_adjugate_entry_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M => (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).adjugate i j)
      (trivializationAt E (TangentSpace I) α).baseSet := by
  exact Matrix.contMDiffOn_adjugate_entry (A := Tensor.Coordinates.chartGramMatrix (I := I) g α)
    (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α) i j

def chartGramOnE (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) i j

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartGramOnE_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartGramOnE (I := I) g α i j y =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) i j := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (y : E) :
    chartGramOnE (I := I) g α i j y = chartGramOnE (I := I) g α j i y := by
  exact DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_symm g α _ i j

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j) (extChartAt I α).target := by
  exact Tensor.Coordinates.contDiffOn_comp_extChartAt_symm α
    (Tensor.Coordinates.chartGramMatrix_entry_contMDiffOn (I := I) g α i j)

omit [NeZero (Module.finrank ℝ E)] in
lemma chartGramOnE_differentiableAt_interior
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartGramOnE (I := I) g α i j) y := by
  exact ((chartGramOnE_contDiffOn (I := I) g α i j).contDiffAt
    (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)

end DifferentialGeometry.Geometry.Operator
