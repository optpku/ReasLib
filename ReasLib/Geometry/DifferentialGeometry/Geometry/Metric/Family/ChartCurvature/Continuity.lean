/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Riemann.Defs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative

/-!
# Continuous dependence of curvature on the spatial two-jet

The parameter may encode time, a moving base point, or both. Only the values
of the metric and its first two spatial derivatives along the chosen points
are assumed continuous. No differentiability in the parameter is needed.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Continuity of the spatial two-jet of a metric in one chart, evaluated at
a possibly varying coordinate point. -/
structure ChartGramJetContinuousOn (g : P → SmoothRiemannianMetric I M)
    (α : M) (y : P → E) (S : Set P) : Prop where
  mem : ∀ p ∈ S, y p ∈ interior (extChartAt I α).target
  entry : ∀ i j, ContinuousOn (fun p => chartGramOnE (g p) α i j (y p)) S
  first : ∀ m i j, ContinuousOn (fun p => partialDeriv m (chartGramOnE (g p) α i j) (y p)) S
  second : ∀ m l i j, ContinuousOn (fun p =>
    partialDeriv m (partialDeriv l (chartGramOnE (g p) α i j)) (y p)) S

namespace ChartGramJetContinuousOn

variable {g : P → SmoothRiemannianMetric I M} {α : M} {y : P → E} {S : Set P}

theorem of_iteratedFDeriv
    (hy : ∀ p ∈ S, y p ∈ interior (extChartAt I α).target)
    (h₀ : ∀ i j, ContinuousOn (fun p => iteratedFDeriv ℝ 0 (chartGramOnE (g p) α i j) (y p)) S)
    (h₁ : ∀ i j, ContinuousOn (fun p => iteratedFDeriv ℝ 1 (chartGramOnE (g p) α i j) (y p)) S)
    (h₂ : ∀ i j, ContinuousOn (fun p => iteratedFDeriv ℝ 2 (chartGramOnE (g p) α i j) (y p)) S) :
    ChartGramJetContinuousOn (I := I) g α y S := by
  refine ⟨hy, ?_, ?_, ?_⟩
  · intro i j
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ ![]).continuous
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_zero_apply] using h.comp_continuousOn (h₀ i j)
  · intro m i j
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
      ![chartModelBasis E m]).continuous
    exact (h.comp_continuousOn (h₁ i j)).congr fun p _ =>
      partialDeriv_eq_iteratedFDeriv_one _ m (y p)
  · intro m l i j
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
      ![chartModelBasis E m, chartModelBasis E l]).continuous
    refine (h.comp_continuousOn (h₂ i j)).congr fun p hp => ?_
    exact partialDeriv_partialDeriv_eq_iteratedFDeriv_two _
      ((chartGramOnE_contDiffOn (g p) α i j).contDiffAt
        (mem_interior_iff_mem_nhds.mp (hy p hp))) m l

variable (h : ChartGramJetContinuousOn (I := I) g α y S)
include h

lemma base (p : P) (hp : p ∈ S) :
    (extChartAt I α).symm (y p) ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
  extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset (h.mem p hp))

lemma inv (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartInvGramOnE (g p) α i j (y p)) S :=
  chartInvGramOnE_continuousOn_of_entries h.base h.entry i j

lemma christoffel (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartChristoffel (g p) α i j k (y p)) S :=
  chartChristoffel_continuousOn_of_entries h.base h.entry h.first i j k

lemma partialInv (m i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => partialDeriv m (chartInvGramOnE (g p) α i j) (y p)) S := by
  refine ContinuousOn.congr ?_ fun p hp =>
    partialDeriv_chartInvGramOnE_eq (g p) α (y p) m i j (h.mem p hp)
  exact (continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
    ((h.inv i a).mul (h.inv b j)).mul (h.first m a b)).neg

lemma partialChristoffel (m i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => partialDeriv m (chartChristoffel (g p) α i j k) (y p)) S := by
  refine ContinuousOn.congr ?_ fun p hp =>
    partialDeriv_chartChristoffel_eq (g p) α m i j k (h.mem p hp)
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun l _ => ?_)
  exact ((h.partialInv m k l).mul (((h.first i l j).add (h.first j l i)).sub (h.first l i j))).add
    ((h.inv k l).mul (((h.second m i l j).add (h.second m j l i)).sub (h.second m l i j)))

lemma riemann (i j k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartRiemannTensor (g p) α i j k l (y p)) S := by
  simp_rw [chartRiemannTensor_def]
  refine ((h.partialChristoffel j i k l).sub (h.partialChristoffel k i j l)).add ?_
  exact continuousOn_finsetSum _ fun m _ =>
    ((h.christoffel j m l).mul (h.christoffel i k m)).sub
      ((h.christoffel k m l).mul (h.christoffel i j m))

lemma ricci (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartRicciTensor (g p) α i k (y p)) S := by
  simp_rw [chartRicciTensor_def]
  exact continuousOn_finsetSum _ fun j _ => h.riemann i j k j

end ChartGramJetContinuousOn

end DifferentialGeometry.Geometry.Curvature
