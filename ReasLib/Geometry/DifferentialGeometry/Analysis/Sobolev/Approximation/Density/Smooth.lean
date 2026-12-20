/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Preliminaries
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.FirstOrderBound

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Chart

variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem exists_chartCutoff
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (α : M) :
    ∃ (δ : ℝ) (η : EuclN → ℝ),
      0 < δ ∧
      Metric.cthickening δ (chartCutoffSupport (I := I) (M := M) α) ⊆
        chartTargetEuclid (I := I) (M := M) α ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ y ∈ Metric.cthickening δ
        (chartCutoffSupport (I := I) (M := M) α), η y = 1) ∧
      tsupport η ⊆ chartTargetEuclid (I := I) (M := M) α := by
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood
    (d := Module.finrank ℝ E)
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)

omit [FiniteDimensional ℝ E] in
lemma norm_le_one_of_range_Icc
    {η : EuclN → ℝ}
    (hη_range : Set.range η ⊆ Set.Icc (0 : ℝ) 1) (x : EuclN) :
    ‖η x‖ ≤ 1 := by
  have hx : η x ∈ Set.Icc (0 : ℝ) 1 :=
    hη_range (Set.mem_range_self x)
  have h1 : 0 ≤ η x := hx.1
  have h2 : η x ≤ 1 := hx.2
  rw [Real.norm_of_nonneg h1]
  exact h2

omit [FiniteDimensional ℝ E] in
lemma exists_grad_bound_of_compactSupport_smooth
    {η : EuclN → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_compact : HasCompactSupport η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclN, ‖fderiv ℝ η x‖ ≤ C := by
  classical
  have h_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have h_cont_fderiv : Continuous (fun x : EuclN => fderiv ℝ η x) :=
    hη_smooth.continuous_fderiv h_ne_zero
  have h_cont_norm : Continuous (fun x : EuclN => ‖fderiv ℝ η x‖) :=
    h_cont_fderiv.norm
  have h_zero_off : ∀ x : EuclN, x ∉ tsupport η → fderiv ℝ η x = 0 := by
    intro x hx
    have h_mem : (tsupport η)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hx
    have h_eq : (η =ᶠ[𝓝 x] fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem h_mem
        (fun y hy => image_eq_zero_of_notMem_tsupport hy)
    rw [Filter.EventuallyEq.fderiv_eq h_eq]
    simp
  set K : Set EuclN := tsupport η with hK_def
  have hK_compact : IsCompact K := hη_compact
  have h_bdd : ∃ C : ℝ, ∀ x ∈ K, ‖fderiv ℝ η x‖ ≤ C := by
    by_cases hKn : K.Nonempty
    · obtain ⟨x₀, _hx₀K, hx₀_max⟩ :=
        hK_compact.exists_isMaxOn hKn h_cont_norm.continuousOn
      exact ⟨‖fderiv ℝ η x₀‖, fun x hx => hx₀_max hx⟩
    · refine ⟨0, ?_⟩
      intro x hx
      exact (hKn ⟨x, hx⟩).elim
  obtain ⟨C₀, hC₀⟩ := h_bdd
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact (hC₀ x hx).trans (le_max_left _ _)
  · rw [h_zero_off x hx]
    simp only [norm_zero]
    exact le_trans zero_le_one (le_max_right _ _)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
