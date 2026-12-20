/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace Measure


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def chartDensity (g : SmoothRiemannianMetric I M) (x₀ : M) : M → ℝ :=
  fun x => Real.sqrt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g x₀ x).det

lemma chartDensity_pos
    (g : SmoothRiemannianMetric I M) (x₀ : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    0 < chartDensity g x₀ x :=
  Real.sqrt_pos.mpr (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) g x₀ hx)
lemma chartDensity_contMDiffOn
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity g x₀)
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  intro x hx
  have hdet := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_contMDiffOn (I := I) g x₀ x hx
  have hpos_ne : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x).det ≠ 0 :=
    ne_of_gt (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) g x₀ hx)
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ x).det :=
    Real.contDiffAt_sqrt hpos_ne
  have := hsqrt.comp_contMDiffWithinAt (f :=
      fun y : M => (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x₀ y).det) hdet
  exact this

def chartDensityOnE (g : SmoothRiemannianMetric I M) (x₀ : M) : E → ℝ :=
  fun y => chartDensity (I := I) g x₀ ((extChartAt I x₀).symm y)

lemma chartDensityOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartDensityOnE (I := I) g x₀)
      (extChartAt I x₀).target := by
  exact DifferentialGeometry.Tensor.Coordinates.contDiffOn_comp_extChartAt_symm x₀
    (chartDensity_contMDiffOn (I := I) g x₀)

noncomputable def modelHaar : MeasureTheory.Measure E := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).addHaar

instance modelHaar_isAddHaarMeasure :
    MeasureTheory.Measure.IsAddHaarMeasure (modelHaar (E := E)) := by
  unfold modelHaar
  infer_instance

theorem map_toEuclidean_modelHaar_eq_volume :
    MeasureTheory.Measure.map (toEuclidean (E := E)) (modelHaar (E := E)) =
      (MeasureTheory.volume :
        MeasureTheory.Measure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  classical
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hb :
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).map
        (toEuclidean (E := E)).toLinearEquiv = b.toBasis := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp [b]
  exact (Module.Basis.map_addHaar (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
    (toEuclidean (E := E))).trans (hb ▸ b.addHaar_eq_volume)

theorem measurePreserving_toEuclidean_modelHaar :
    MeasurePreserving (toEuclidean (E := E)) (modelHaar (E := E)) volume :=
  ⟨(toEuclidean (E := E)).continuous.measurable, map_toEuclidean_modelHaar_eq_volume⟩

theorem measurePreserving_toEuclidean_symm_modelHaar :
    MeasurePreserving (toEuclidean (E := E)).symm volume (modelHaar (E := E)) :=
  MeasurePreserving.symm (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv
    measurePreserving_toEuclidean_modelHaar

def chartLocalMeasure
    (g : SmoothRiemannianMetric I M) (x₀ : M) : MeasureTheory.Measure M :=
  MeasureTheory.Measure.map (extChartAt I x₀).symm
    (((modelHaar (E := E)).restrict (extChartAt I x₀).target).withDensity
      (fun y : E =>
        ENNReal.ofReal
          (chartDensity g x₀ ((extChartAt I x₀).symm y))))

lemma chartLocalMeasure_def
    (g : SmoothRiemannianMetric I M) (x₀ : M) :
    chartLocalMeasure (I := I) g x₀ =
      MeasureTheory.Measure.map (extChartAt I x₀).symm
        (((modelHaar (E := E)).restrict (extChartAt I x₀).target).withDensity
          (fun y : E =>
            ENNReal.ofReal
              (chartDensity g x₀ ((extChartAt I x₀).symm y)))) := rfl

end Measure
end Integral
end DifferentialGeometry
