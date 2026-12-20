/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Pushforward
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.LinearFamilies
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.L2Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartPartialUniformBound.UniformBound
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private lemma cutoffComponentEuclid_contDiff'
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiff ℝ ∞
      (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx) := by
  classical
  rw [cutoffComponentEuclid_eq_chartPushedRaw]
  refine
    DifferentialGeometry.Analysis.Sobolev.Chart.contDiff_chartPushedRaw
    (I := I) (M := M) ?_ ?_
  · exact cutoffComponentScalar_contMDiff
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx
  · exact cutoffComponentScalar_tsupport_subset_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffComponentEuclid_hasCompactSupport'
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    HasCompactSupport
      (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx) := by
  rw [cutoffComponentEuclid_eq_chartPushedRaw]
  exact
    DifferentialGeometry.Analysis.Sobolev.Chart.hasCompactSupport_chartPushedRaw
    (I := I) (M := M)
    (cutoffComponentScalar_tsupport_subset_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffComponentEuclid_tsupport_subset'
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      ⊆ chartTargetEuclid (I := I) (M := M) α := by
  rw [cutoffComponentEuclid_eq_chartPushedRaw]
  exact
    DifferentialGeometry.Analysis.Sobolev.Chart.tsupport_chartPushedRaw_subset_target
    (I := I) (M := M)
    (cutoffComponentScalar_tsupport_subset_source
      (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffComponentEuclid_memW1p
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hp_one : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h_W1 : MemWkp (d := Module.finrank ℝ E) 1 2
      (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
    MemWkp_of_smooth_compactSupport (d := Module.finrank ℝ E) hΩ_open
      (cutoffComponentEuclid_contDiff' (I := I) (M := M) g r s S α Idx Jdx)
      (cutoffComponentEuclid_hasCompactSupport' (I := I) (M := M)
        g r s S α Idx Jdx)
      (cutoffComponentEuclid_tsupport_subset' (I := I) (M := M)
        g r s S α Idx Jdx)
      hp_one 1
  exact MemWkp.one_iff_memW1p.mp h_W1

omit [NeZero (Module.finrank ℝ E)] in
lemma chosenWeakPartialOrZero_cutoffComponentEuclid_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) :
    MemLp
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α Idx Jdx)
        (chartTargetEuclid (I := I) (M := M) α)) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  have h := chosenWeakPartialOrZero_memLp_of_mem
    (cutoffComponentEuclid_memW1p (I := I) (M := M) g r s S α Idx Jdx) k
  rwa [chartLebesgueMeasure]

private def smoothCutoffChartPartialLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chosenWeakPartialOrZero_cutoffComponentEuclid_memLp
    (I := I) (M := M) g r s S α P₀.1 P₀.2 k).toLp _

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothCutoffChartPartialLp_coeFn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ((smoothCutoffChartPartialLp (I := I) (M := M) g r s S α P₀ k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (cutoffComponentEuclid (I := I) (M := M) g r s S.toCcTensor α P₀.1 P₀.2)
        (chartTargetEuclid (I := I) (M := M) α) := by
  unfold smoothCutoffChartPartialLp
  exact MemLp.coeFn_toLp _

private def smoothCutoffChartPartialLpCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    SmoothCcTensorH1 g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) α) := by
  let F : SmoothCcTensorH1 g r s →ₗ[ℝ] (EuclN → ℝ) :=
    { toFun := fun S => cutoffComponentEuclid g r s S.toCcTensor α P₀.1 P₀.2
      map_add' := fun S T => by
        rw [SmoothCcTensorH1.toCcTensor_add, cutoffComponentEuclid_add]
        rfl
      map_smul' := fun c S => by
        rw [SmoothCcTensorH1.toCcTensor_smul, cutoffComponentEuclid_smul]
        rfl }
  refine weakPartialLpCLM (p := 2) (chartTargetEuclid_isOpen (I := I) α) F
    (fun S => cutoffComponentEuclid_memW1p g r s S α P₀.1 P₀.2) ?_ k
  obtain ⟨D, hD, h⟩ := exists_const_sum_eLpNorm_chosenWeakPartialOrZero_cutoffComponentEuclid_le_uniform
    g r s α
  exact ⟨D, hD, fun S => h S P₀.1 P₀.2⟩

def eigenvectorCutoffChartPartialCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    TensorH1Compl g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  ContinuousLinearMap.extend
    (smoothCutoffChartPartialLpCLM (I := I) (M := M) g r s α P₀ k)
    (smoothToTensorH1Compl (I := I) (M := M) g r s)

omit [NeZero (Module.finrank ℝ E)] in
theorem eigenvectorCutoffChartPartialCLM_smoothToTensorH1Compl
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensorH1 g r s) (α : M)
    (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P₀ k
        (smoothToTensorH1Compl (I := I) (M := M) g r s S) =
      smoothCutoffChartPartialLp (I := I) (M := M) g r s S α P₀ k := by
  unfold eigenvectorCutoffChartPartialCLM
  rw [ContinuousLinearMap.extend_eq
    (smoothCutoffChartPartialLpCLM (I := I) (M := M) g r s α P₀ k)
    (denseRange_smoothToTensorH1Compl (I := I) (M := M) g r s)
    (isUniformInducing_smoothToTensorH1Compl (I := I) (M := M) g r s) S]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- The chart derivative acts on the full Sobolev completion. -/
theorem eigenvectorCutoffChartPartialCLM_hasWeakPartialDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E))
    (v : TensorH1Compl g r s) :
    DeGiorgi.HasWeakPartialDeriv k (eigenvectorCutoffChartPartialCLM g r s α P₀ k v)
      (tensorL2ChartComponentCutoff g r s (TensorH1ComplToTensorL2 g r s v) α P₀)
      (chartTargetEuclid (I := I) α) := by
  refine hasWeakPartialDeriv_of_denseRange (p := 2) (denseRange_smoothToTensorH1Compl g r s)
    (Ω := chartTargetEuclid (I := I) α) k
    ((tensorL2ChartComponentCutoffCLM g r s α P₀).continuous.comp (TensorH1ComplToTensorL2 g r s).continuous)
    (eigenvectorCutoffChartPartialCLM g r s α P₀ k).continuous ?_ v
  intro S
  rw [Function.comp_apply, tensorL2ChartComponentCutoffCLM_apply,
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe,
    eigenvectorCutoffChartPartialCLM_smoothToTensorH1Compl]
  exact (chosenWeakPartialOrZero_isWeakPartial_of_mem
    (cutoffComponentEuclid_memW1p g r s S α P₀.1 P₀.2) k).congr_ae
      (tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn g r s S.toCcTensor α P₀).symm
      (smoothCutoffChartPartialLp_coeFn g r s S α P₀ k).symm

def eigenvectorCutoffChartPartialLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (i.fst.val)⁻¹ •
    eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P₀ k
      (eigenvectorResolvent (I := I) (M := M) g r s i)

theorem eigenvectorCutoffChartPartialLp_approx_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    (i.fst.val)⁻¹ •
        eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P₀ k
          (smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)) =
      (i.fst.val)⁻¹ •
        (chosenWeakPartialOrZero_cutoffComponentEuclid_memLp (I := I) (M := M)
          g r s
          (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
          α P₀.1 P₀.2 k).toLp
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (cutoffComponentEuclid (I := I) (M := M) g r s
              (eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor α P₀.1 P₀.2)
            (chartTargetEuclid (I := I) (M := M) α)) := by
  rw [eigenvectorCutoffChartPartialCLM_smoothToTensorH1Compl
    (I := I) (M := M) g r s
    (eigenvectorSmoothApprox (I := I) (M := M) g r s i n) α P₀ k]
  rfl

theorem eigenvectorCutoffChartPartialLp_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P₀ k
          (smoothToTensorH1Compl (I := I) (M := M) g r s
            (eigenvectorSmoothApprox (I := I) (M := M) g r s i n)))
      atTop
      (𝓝 (eigenvectorCutoffChartPartialLp (I := I) (M := M)
        g r s i α P₀ k)) := by
  have h_clm :=
    ((eigenvectorCutoffChartPartialCLM
        (I := I) (M := M) g r s α P₀ k).continuous.tendsto _).comp
      (eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h_smul := h_clm.const_smul (i.fst.val)⁻¹
  simp only [Function.comp_def] at h_smul
  exact h_smul

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
