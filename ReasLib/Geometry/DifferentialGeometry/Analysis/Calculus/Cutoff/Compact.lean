/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.Manifold.ContMDiff.Extension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Cutoff.Basic
import Mathlib.Geometry.Manifold.Metrizable

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped ContDiff Manifold Topology

theorem exists_bump_compact
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  obtain ⟨χ, hχ, hp⟩ := hK.exists_contMDiff_cutoff (I := 𝓘(ℝ, E)) (n := ⊤) hU hKU
  exact ⟨χ, hχ.contDiff, hp⟩

theorem exists_bump_compact_with_fderiv_bound
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[nhdsSet K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ χ x‖ ≤ C := by
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range⟩ :=
    exists_bump_compact hK hU hKU
  refine ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range, ?_⟩
  have h_fderiv_cont : Continuous (fderiv ℝ χ) :=
    hχ_smooth.continuous_fderiv (by simp)
  have h_norm_cont : Continuous (fun x : E => ‖fderiv ℝ χ x‖) := h_fderiv_cont.norm
  have h_fderiv_compact : HasCompactSupport (fderiv ℝ χ) := hχ_compact.fderiv ℝ
  have h_norm_compact : HasCompactSupport (fun x : E => ‖fderiv ℝ χ x‖) := by
    apply h_fderiv_compact.comp_left
    simp
  obtain ⟨C₀, hC₀⟩ := h_norm_cont.bddAbove_range_of_hasCompactSupport h_norm_compact
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  exact (hC₀ ⟨x, rfl⟩).trans (le_max_left _ _)

theorem exists_bump_nhds
    {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {K : Set M}
    (hK : IsCompact K) :
    ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 := by
  obtain ⟨χ, hχ, hc, he, _⟩ := hK.exists_contMDiff_cutoff (I := I) (n := ⊤) isOpen_univ
    (subset_univ _)
  exact ⟨χ, hχ, hc, he⟩

theorem exists_mfd_bump
    {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {K U : Set M}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  exact hK.exists_contMDiff_cutoff hU hKU

theorem exists_contDiffOn_cutoff_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {S U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ n f (S ∩ U)) {x : E} (hx : x ∈ U) :
    ∃ g : E → F, ContDiffOn ℝ n g S ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, hχsupp, hχone, hχU, _⟩ := exists_bump_compact
    isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have hχn : ContDiff ℝ n χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨fun y => χ y • f y, contDiffOn_cutoff_smul hU hχn hχU hf,
    hχsupp.smul_right, ?_⟩
  have hχone' : χ =ᶠ[𝓝 x] 1 := by simpa only [nhdsSet_singleton] using hχone
  filter_upwards [hχone'] with y hy
  rw [hy, Pi.one_apply, one_smul]

end DifferentialGeometry.Analysis
