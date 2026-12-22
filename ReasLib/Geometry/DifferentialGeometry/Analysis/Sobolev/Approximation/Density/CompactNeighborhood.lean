/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.SmoothCutoff
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Smooth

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

lemma exists_compact_neighborhood_of_tsupport_pou
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] (α : M) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ (chartAt H α).source ∧
      tsupport
        ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
          : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ interior K := by
  have : LocallyCompactSpace M :=
    DifferentialGeometry.Integral.Measure.locallyCompactSpace_of_chartedSpace
      E H I M
  have h_tsupp_compact : IsCompact
      (tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)) := (isClosed_tsupport _).isCompact
  have h_tsupp_chart : tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
  obtain ⟨L, hL_compact, h_tsupp_in_int_L, hL_sub_chart⟩ :=
    exists_compact_between h_tsupp_compact (chartAt H α).open_source h_tsupp_chart
  exact ⟨L, hL_compact, hL_sub_chart, h_tsupp_in_int_L⟩

lemma exists_manifold_cutoff_one_on_tsupport_pou
    [T2Space M] [SigmaCompactSpace M] (α : M)
    {K : Set M} (hK_compact : IsCompact K)
    (h_tsupp_in_int_K : tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ interior K) :
    ∃ η : M → ℝ, ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      Function.support η = interior K ∧
      (∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
        I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), η x = 1) ∧
      tsupport η ⊆ K := by
  have hc := hK_compact.of_isClosed_subset (isClosed_tsupport _)
    (h_tsupp_in_int_K.trans interior_subset)
  obtain ⟨η, hd, hr, hs, ho⟩ :=
    SmoothCutoff.exists_contMDiff_support_eq_one_near I hc isOpen_interior h_tsupp_in_int_K
  refine ⟨η, hd, hr, hs, fun x hx ↦ ?_, ?_⟩
  · exact interior_subset (s := {y | η y = 1}) (ho hx)
  · rw [tsupport, hs]
    exact closure_minimal interior_subset hK_compact.isClosed

def chartCutoffEuclidean (α : M) (η_M : M → ℝ) : EuclN → ℝ := by
  classical
  exact fun y =>
    if y ∈ chartTargetEuclid (I := I) (M := M) α then
      η_M ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    else 0

omit [IsManifold I ∞ M] in
lemma etaEuclid_apply_of_mem (α : M) (η_M : M → ℝ)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartCutoffEuclidean (I := I) (M := M) α η_M y =
      η_M ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  unfold chartCutoffEuclidean
  simp [hy]

omit [IsManifold I ∞ M] in
lemma etaEuclid_apply_of_notMem (α : M) (η_M : M → ℝ)
    {y : EuclN} (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartCutoffEuclidean (I := I) (M := M) α η_M y = 0 := by
  classical
  unfold chartCutoffEuclidean
  simp [hy]

omit [IsManifold I ∞ M] in
lemma chartImage_tsupport_subset_chartTargetEuclid (α : M) (η_M : M → ℝ)
    (h_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source) :
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
      tsupport η_M ⊆ chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  obtain ⟨x, hx_tsupp, hxy⟩ := hy
  have hx_chart : x ∈ (chartAt H α).source := h_tsupp_chart hx_tsupp
  have hx_ext : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hx_chart
  have h_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx_ext
  rw [← hxy]
  exact ⟨extChartAt I α x, h_target, rfl⟩

omit [IsManifold I ∞ M] in
lemma etaEuclid_zero_off_chartImage_tsupport (α : M) (η_M : M → ℝ)
    {y : EuclN}
    (hy_off : y ∉ (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
      tsupport η_M) :
    chartCutoffEuclidean (I := I) (M := M) α η_M y = 0 := by
  classical
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [etaEuclid_apply_of_mem (I := I) (M := M) α η_M hy_target]
    set z : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hz_def
    by_contra hηne
    apply hy_off
    have hz_support : z ∈ Function.support η_M := by
      simp only [Function.mem_support, ne_eq]; exact hηne
    have hz_tsupp : z ∈ tsupport η_M := subset_tsupport _ hz_support
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
      exact hy_target
    have hy_eq : (toEuclidean (E := E)) (extChartAt I α z) = y := by
      have hz_eq : extChartAt I α z = (toEuclidean (E := E)).symm y :=
        (extChartAt I α).right_inv hsymm_target
      rw [hz_eq, (toEuclidean (E := E)).apply_symm_apply]
    exact ⟨z, hz_tsupp, hy_eq⟩
  · exact etaEuclid_apply_of_notMem (I := I) (M := M) α η_M hy_target

omit [IsManifold I ∞ M] in
lemma tsupport_etaEuclid_subset_chartImage (α : M) (η_M : M → ℝ)
    (h_tsupp_compact : IsCompact (tsupport η_M))
    (h_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source) :
    tsupport (chartCutoffEuclidean (I := I) (M := M) α η_M) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
        tsupport η_M := by
  classical
  have h_image_compact : IsCompact
      ((fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M) :=
    kEuclid_compact (I := I) (M := M)
      α h_tsupp_compact h_tsupp_chart
  have h_image_closed : IsClosed _ := h_image_compact.isClosed
  have h_support_in : Function.support (chartCutoffEuclidean (I := I) (M := M) α η_M) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
        tsupport η_M := by
    intro y hy
    by_contra hy_off
    have h_zero := etaEuclid_zero_off_chartImage_tsupport (I := I) (M := M)
      α η_M hy_off
    simp only [Function.mem_support, ne_eq] at hy
    exact hy h_zero
  change closure (Function.support (chartCutoffEuclidean (I := I) (M := M) α η_M)) ⊆ _
  exact subset_trans (closure_mono h_support_in) h_image_closed.closure_subset

lemma contDiff_etaEuclid [I.Boundaryless] (α : M) (η_M : M → ℝ)
    (hη_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η_M)
    (hη_compact : HasCompactSupport η_M)
    (h_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source) :
    ContDiff ℝ (⊤ : ℕ∞) (chartCutoffEuclidean (I := I) (M := M) α η_M) := by
  classical
  set f : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) α η_M with hf_def
  set Sα : Set EuclN :=
    (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M
    with hSα_def
  have hSα_compact : IsCompact Sα :=
    kEuclid_compact (I := I) (M := M)
      α hη_compact h_tsupp_chart
  have hSα_closed : IsClosed Sα := hSα_compact.isClosed
  have hSα_subset_target : Sα ⊆ chartTargetEuclid (I := I) (M := M) α :=
    chartImage_tsupport_subset_chartTargetEuclid (I := I) (M := M)
      α η_M h_tsupp_chart
  have h_f_zero_off_Sα : ∀ y, y ∉ Sα → f y = 0 := fun y hy =>
    etaEuclid_zero_off_chartImage_tsupport (I := I) (M := M) α η_M hy
  have h_cover : ∀ y : EuclN,
      y ∈ chartTargetEuclid (I := I) (M := M) α ∨ y ∈ Sαᶜ := by
    intro y
    by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
    · exact Or.inl hy
    · refine Or.inr ?_
      simp only [Set.mem_compl_iff]
      intro hy_Sα
      exact hy (hSα_subset_target hy_Sα)
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases h_cover y with hy_target | hy_off_Sα
  · have h_open_target : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      chartTargetEuclid_isOpen (I := I) (M := M) α
    have hy_nhds : chartTargetEuclid (I := I) (M := M) α ∈ 𝓝 y :=
      h_open_target.mem_nhds hy_target
    set g : EuclN → ℝ := fun y =>
      η_M ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) with hg_def
    have hf_eq_g_on_target : ∀ y' ∈ chartTargetEuclid (I := I) (M := M) α,
        f y' = g y' := fun y' hy' =>
      etaEuclid_apply_of_mem (I := I) (M := M) α η_M hy'
    have hf_eq_g_evt : f =ᶠ[𝓝 y] g :=
      Filter.eventually_of_mem hy_nhds (fun y' hy' => hf_eq_g_on_target y' hy')
    suffices hg_at : ContDiffAt ℝ ∞ g y from hg_at.congr_of_eventuallyEq hf_eq_g_evt
    set z : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hz_def
    have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
      exact hy_target
    have hz_source : z ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hsymm_target
    have hz_chart : z ∈ (chartAt H α).source := by
      rw [extChartAt_source] at hz_source; exact hz_source
    have hη_at : ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞ η_M z :=
      hη_smooth.contMDiffAt
    have hη_at_local :
        ContDiffWithinAt ℝ ∞
          (fun e : E => η_M ((extChartAt I α).symm e))
          (extChartAt I α).target ((toEuclidean (E := E)).symm y) := by
      have hη_at' : ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞ η_M z := hη_at
      have h_ext_inv_on : ContMDiffOn (modelWithCornersSelf ℝ E) I ∞
          (extChartAt I α).symm (extChartAt I α).target :=
        contMDiffOn_extChartAt_symm α
      have h_ext_inv : ContMDiffWithinAt
          (modelWithCornersSelf ℝ E) I ∞
          (extChartAt I α).symm
          (extChartAt I α).target ((toEuclidean (E := E)).symm y) :=
        h_ext_inv_on _ hsymm_target
      have h_sym_at :
          ContMDiffWithinAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ)
            ∞ (fun e : E => η_M ((extChartAt I α).symm e)) (extChartAt I α).target
            ((toEuclidean (E := E)).symm y) := by
        have h_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = z := rfl
        rw [show (fun e : E => η_M ((extChartAt I α).symm e)) =
            η_M ∘ (extChartAt I α).symm from rfl]
        refine ContMDiffWithinAt.comp (t := Set.univ)
          ((toEuclidean (E := E)).symm y) ?_ h_ext_inv ?_
        · have : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = z := rfl
          rw [this]
          exact hη_at'.contMDiffWithinAt
        · exact Set.mapsTo_univ _ _
      rw [contMDiffWithinAt_iff_contDiffWithinAt] at h_sym_at
      exact h_sym_at
    have h_toEuclSymm_smooth : ContDiff ℝ (⊤ : ℕ∞)
        (fun y' : EuclN => (toEuclidean (E := E)).symm y') :=
      (toEuclidean (E := E)).symm.contDiff
    have h_target_ext_open : IsOpen (extChartAt I α).target :=
      isOpen_extChartAt_target (I := I) α
    have h_target_nhds : (extChartAt I α).target ∈ 𝓝
        ((toEuclidean (E := E)).symm y) :=
      h_target_ext_open.mem_nhds hsymm_target
    have h_outer_at :
        ContDiffAt ℝ ∞ (fun e : E => η_M ((extChartAt I α).symm e))
          ((toEuclidean (E := E)).symm y) :=
      hη_at_local.contDiffAt h_target_nhds
    exact h_outer_at.comp y h_toEuclSymm_smooth.contDiffAt
  · have h_Sα_compl_open : IsOpen (Sα : Set EuclN)ᶜ := hSα_closed.isOpen_compl
    have hy_nhds : (Sα : Set EuclN)ᶜ ∈ 𝓝 y :=
      h_Sα_compl_open.mem_nhds hy_off_Sα
    have hf_zero_evt : f =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem hy_nhds (fun y' hy' =>
        h_f_zero_off_Sα y' hy')
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ => (0 : ℝ)) y).congr_of_eventuallyEq
      hf_zero_evt

omit [IsManifold I ∞ M] in
lemma etaEuclid_range_Icc (α : M) (η_M : M → ℝ)
    (hη_range : Set.range η_M ⊆ Set.Icc (0 : ℝ) 1) :
    Set.range (chartCutoffEuclidean (I := I) (M := M) α η_M) ⊆ Set.Icc (0 : ℝ) 1 := by
  classical
  rintro v ⟨y, hy⟩
  by_cases hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [etaEuclid_apply_of_mem (I := I) (M := M) α η_M hy_target] at hy
    rw [← hy]
    exact hη_range (Set.mem_range_self _)
  · rw [etaEuclid_apply_of_notMem (I := I) (M := M) α η_M hy_target] at hy
    rw [← hy]
    exact ⟨le_refl _, zero_le_one⟩

lemma etaEuclid_eq_one_of_eta_eq_one
    [T2Space M] [SigmaCompactSpace M] (α : M) (η_M : M → ℝ)
    (hη_one : ∀ x ∈ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
      I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ), η_M x = 1)
    {y : EuclN}
    (hy : y ∈ (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) ''
      tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    chartCutoffEuclidean (I := I) (M := M) α η_M y = 1 := by
  classical
  obtain ⟨x, hx_support, hxy⟩ := hy
  have hx_chart : x ∈ (chartAt H α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α hx_support
  have hx_ext : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hx_chart
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α := by
    rw [← hxy]
    exact ⟨extChartAt I α x, (extChartAt I α).map_source hx_ext, rfl⟩
  rw [etaEuclid_apply_of_mem (I := I) (M := M) α η_M hy_target]
  set z : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hz_def
  have hsymm_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy_target
    exact hy_target
  have hz_source : z ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hsymm_target
  have hz_eq_x : z = x := by
    have h_chart : extChartAt I α z = (toEuclidean (E := E)).symm y :=
      (extChartAt I α).right_inv hsymm_target
    have h_x_chart : extChartAt I α x = (toEuclidean (E := E)).symm y := by
      have : (toEuclidean (E := E)) (extChartAt I α x) = y := hxy
      have := congr_arg ((toEuclidean (E := E)).symm) this
      rw [(toEuclidean (E := E)).symm_apply_apply] at this
      exact this
    have h_eq : extChartAt I α z = extChartAt I α x := h_chart.trans h_x_chart.symm
    exact (extChartAt I α).injOn hz_source hx_ext h_eq
  rw [hz_eq_x]
  exact hη_one x hx_support

omit [IsManifold I ∞ M] in
lemma hasCompactSupport_etaEuclid (α : M) (η_M : M → ℝ)
    (hη_compact : HasCompactSupport η_M)
    (h_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source) :
    HasCompactSupport (chartCutoffEuclidean (I := I) (M := M) α η_M) := by
  have h_tsupp_compact_image : IsCompact
      ((fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M) :=
    kEuclid_compact (I := I) (M := M) α
      hη_compact h_tsupp_chart
  have hf_support_in : tsupport (chartCutoffEuclidean (I := I) (M := M) α η_M) ⊆
      (fun x : M => (toEuclidean (E := E)) (extChartAt I α x)) '' tsupport η_M :=
    tsupport_etaEuclid_subset_chartImage (I := I) (M := M) α η_M
      hη_compact h_tsupp_chart
  refine HasCompactSupport.intro' (K := _) h_tsupp_compact_image
    h_tsupp_compact_image.isClosed ?_
  intro y hy_off
  have : y ∉ tsupport (chartCutoffEuclidean (I := I) (M := M) α η_M) :=
    fun h => hy_off (hf_support_in h)
  exact image_eq_zero_of_notMem_tsupport this

lemma exists_grad_bound_etaEuclid [I.Boundaryless] (α : M) (η_M : M → ℝ)
    (hη_smooth : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ η_M)
    (hη_compact : HasCompactSupport η_M)
    (h_tsupp_chart : tsupport η_M ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclN, ‖fderiv ℝ (chartCutoffEuclidean (I := I) (M := M) α η_M) x‖ ≤
      C := by
  set f : EuclN → ℝ := chartCutoffEuclidean (I := I) (M := M) α η_M
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_etaEuclid (I := I) (M := M) α η_M hη_smooth hη_compact h_tsupp_chart
  have hf_compact : HasCompactSupport f :=
    hasCompactSupport_etaEuclid (I := I) (M := M) α η_M hη_compact h_tsupp_chart
  exact exists_grad_bound_of_compactSupport_smooth hf_smooth hf_compact

end Chart
end Sobolev
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Sobolev

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

lemma exists_iteratedFDeriv_norm_bound_on_compactR
    {f : EuclN → ℝ} {s : Set EuclN} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s)
    {K : Set EuclN} (hK : IsCompact K) (hKs : K ⊆ s) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l ≤ N, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l f y‖ ≤ C := by
  classical
  have h_uniq : UniqueDiffOn ℝ s := hs.uniqueDiffOn
  have h_per_order : ∀ l : ℕ, ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ y ∈ K,
      ‖iteratedFDeriv ℝ l f y‖ ≤ Cl := by
    intro l
    by_cases hKne : K.Nonempty
    · have h_iter_contOn : ContinuousOn (fun y => iteratedFDerivWithin ℝ l f s y) s :=
        hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) h_uniq
      have h_iter_K : ContinuousOn (iteratedFDerivWithin ℝ l f s) K :=
        h_iter_contOn.mono hKs
      have h_norm_K : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ l f s y‖) K :=
        continuous_norm.comp_continuousOn h_iter_K
      obtain ⟨y₀, _, hy₀_max⟩ := hK.exists_isMaxOn hKne h_norm_K
      refine ⟨‖iteratedFDerivWithin ℝ l f s y₀‖, norm_nonneg _, fun y hy => ?_⟩
      have h₁ : ‖iteratedFDerivWithin ℝ l f s y‖ ≤
          ‖iteratedFDerivWithin ℝ l f s y₀‖ := hy₀_max hy
      rwa [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) l hs (hKs hy)] at h₁
    · exact ⟨0, le_refl _, fun y hy => absurd ⟨y, hy⟩ hKne⟩
  choose Cl hCl_nn hCl using h_per_order
  refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ Cl, ?_, ?_⟩
  · exact le_trans (hCl_nn 0)
      (Finset.le_sup' Cl (Finset.mem_range.mpr (Nat.succ_pos N)))
  · intro l hl y hy
    exact (hCl l y hy).trans
      (Finset.le_sup' Cl (Finset.mem_range.mpr (by omega)))

end DifferentialGeometry.Analysis.Sobolev
