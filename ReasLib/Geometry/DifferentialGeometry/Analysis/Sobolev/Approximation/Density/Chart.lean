/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Preliminaries
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.CompactNeighborhood
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.BanachCompleteness.BanachManifold
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.CrossChartBounds.CrossChartAe
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

/-! # Smooth density at every finite order in the chart Sobolev norm

For each partition function choose a compact neighbourhood inside the
chart. The almost-everywhere pullback bound and the approximation theorem
both use that same neighbourhood.
-/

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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
lemma chartPullback_sub (α : M)
    (ψ₁ ψ₂ : EuclN → ℝ) :
    chartPullback I α (fun y => ψ₁ y - ψ₂ y) =
      fun x => chartPullback I α ψ₁ x - chartPullback I α ψ₂ x := by
  classical
  funext x
  by_cases hx : x ∈ (chartAt H α).source
  · simp [chartPullback_apply_of_mem (I := I) (M := M) α _ hx]
  · simp [chartPullback_apply_of_notMem (I := I) (M := M) α _ hx]

omit [IsManifold I ∞ M] in
lemma chartPullback_finset_sum (α : M)
    {ι : Type*} (S : Finset ι) (ψ : ι → EuclN → ℝ) :
    chartPullback I α (fun y => ∑ i ∈ S, ψ i y) =
      fun x => ∑ i ∈ S, chartPullback I α (ψ i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      funext x
      simp only [Finset.sum_empty]
      by_cases hx : x ∈ (chartAt H α).source
      · simp [chartPullback_apply_of_mem (I := I) (M := M) α _ hx]
      · simp [chartPullback_apply_of_notMem (I := I) (M := M) α _ hx]
  | insert i S hiS ih =>
      have h_eq : (fun y => ∑ j ∈ insert i S, ψ j y) =
          (fun y => ψ i y + ∑ j ∈ S, ψ j y) := by
        funext y; rw [Finset.sum_insert hiS]
      rw [h_eq, chartPullback_add (I := I) (M := M) α _ _, ih]
      funext x
      rw [Finset.sum_insert hiS]

lemma fun_eq_finset_sum_chartPullback_chartPushed
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    (u : M → ℝ) :
    (fun x : M => u x) =
      fun x =>
        ∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
            (I := I) (M := M),
          chartPullback I α
            (chartPushed (I := I) (M := M)
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x := by
  classical
  funext x
  have h_eq : ∀ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
      chartPullback I α
          (chartPushed (I := I) (M := M)
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M) α u) x =
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x *
          u x := by
    intro α _
    by_cases hxα : x ∈ (chartAt H α).source
    · rw [chartPullback_apply_of_mem (I := I) (M := M) α _ hxα]
      have hx_extchartsource : x ∈ (extChartAt I α).source := by
        rw [DifferentialGeometry.Integral.Measure.extChartAt_source_eq_chartAt_source
          (I := I) (M := M)]
        exact hxα
      have h_symm_toEucl : (toEuclidean (E := E)).symm
          ((toEuclidean (E := E)) ((extChartAt I α) x)) = (extChartAt I α) x :=
        (toEuclidean (E := E)).symm_apply_apply _
      have h_symm_extChart : (extChartAt I α).symm ((extChartAt I α) x) = x :=
        (extChartAt I α).left_inv hx_extchartsource
      unfold chartPushed
      rw [h_symm_toEucl, h_symm_extChart]
    · rw [chartPullback_apply_of_notMem (I := I) (M := M) α _ hxα]
      have h_subord :=
        DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate (I := I) (M := M)
      have h_tsupp : tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source := h_subord α
      have h_x_notin : x ∉ tsupport ((DifferentialGeometry.Integral.Measure.chartAtlasPOU
          I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun h => hxα (h_tsupp h)
      have h_rho_zero :
          (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport h_x_notin
      rw [h_rho_zero]; ring
  rw [Finset.sum_congr rfl h_eq]
  rw [show (∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
      (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x * u x) =
      (∑ α ∈ DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset
        (I := I) (M := M),
        (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M α : M → ℝ) x) * u x
      from by rw [Finset.sum_mul]]
  rw [chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x, one_mul]


open DifferentialGeometry.Integral.Measure

omit [IsManifold I ∞ M] in
/-- The image of a subset of a chart's source belongs to its Euclidean target. -/
theorem image_subset_chartTargetEuclid (α : M) {K : Set M} (hK : K ⊆ (chartAt H α).source) :
    (fun x => toEuclidean (extChartAt I α x)) '' K ⊆ chartTargetEuclid (I := I) α := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (extChartAt I α).map_source (by rw [extChartAt_source]; exact hK hx), rfl⟩

/-- Smooth density in the chart Sobolev norm. -/
theorem contMDiff_dense_in_WkpChart
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    {k : ℕ} {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ (⊤ : ℝ≥0∞))
    {u : M → ℝ} (hu : MemWkpChart (I := I) (M := M) k p u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ v ∧
      wkpNormChart (I := I) (M := M) k p (fun x => u x - v x) ≤
        ENNReal.ofReal ε := by
  classical
  set S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I) (M := M)
    with hS_def
  let ρ := chartAtlasPOU I M
  let T := chartTargetEuclid (I := I) (M := M)
  let F (α : S) := chartPushed ρ α.val u
  let Φ (α : S) (x : M) := toEuclidean (extChartAt I α.val x)
  choose K hK hsrc hint using
    fun α : S => exists_compact_neighborhood_of_tsupport_pou (I := I) (M := M) α.val
  have hsub (α : S) : chartCutoffSupport (I := I) α.val ⊆ Φ α '' interior (K α) := by
    rw [chartCutoffSupport, ← image_comp]
    exact image_mono (hint α)
  have hs (α : S) : Φ α '' K α ⊆ T α.val :=
    image_subset_chartTargetEuclid α.val (hsrc α)
  have hj (γ : M) (α : S) := crossChartAeJoint (I := I) (M := M) k hp_one hp_top
    γ α.val (hK α) (hsrc α)
  let C (α γ : S) := (hj γ.val α).choose
  have hC (α γ : S) : 0 ≤ C α γ := (hj γ.val α).choose_spec.1.le
  let B (α : S) := ∑ γ ∈ S.attach, C α γ
  have hB (α : S) : 0 ≤ B α := Finset.sum_nonneg fun γ _ => hC α γ
  let L := ∑ α ∈ S.attach, B α
  have hL : 0 ≤ L := Finset.sum_nonneg fun α _ => hB α
  let δ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have happ (α : S) : ∃ φ : EuclN → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Φ α '' K α ∧
      Euclidean.iteratedWeakSobolevNorm k p (fun y => F α y - φ y) (T α.val) ≤
        ENNReal.ofReal δ := by
    have ho : IsOpen (Φ α '' interior (K α)) := by
      change IsOpen ((toEuclidean ∘ extChartAt I α.val) '' interior (K α))
      rw [image_comp]
      exact toEuclidean.toHomeomorph.isOpenMap _
        (extChartAt_image_isOpen_of_open_subset_source_of_boundaryless (I := I) α.val
          isOpen_interior (interior_subset.trans (hsrc α)))
    obtain ⟨φ, hφ, hc, ht, hd⟩ := (hu α.val).exists_smooth_approx_supported hp_one hp_top
      (chartTargetEuclid_isOpen α.val) ho ((image_mono interior_subset).trans (hs α))
      (chartCutoffSupport_isCompact α.val) (hsub α)
      (chartPushed_ae_zero_off α.val u Subset.rfl) hδ
    exact ⟨φ, hφ, hc, ht.trans (image_mono interior_subset), hd⟩
  choose φ hφ hc ht hd using happ
  let w (α : S) := chartPullback I α.val (fun y => F α y - φ α y)
  have hw (γ : M) (α : S) :
      Euclidean.MemWkp k p (chartPushed ρ γ (w α)) (T γ) ∧
      Euclidean.iteratedWeakSobolevNorm k p (chartPushed ρ γ (w α)) (T γ) ≤
        ENNReal.ofReal (hj γ α).choose * ENNReal.ofReal δ := by
    have hmem := (hu α.val).sub hp_one (chartTargetEuclid_isOpen α.val)
      (Euclidean.MemWkp.of_contDiff_hasCompactSupport (p := p) hp_one
        (chartTargetEuclid_isOpen (I := I) α.val) (hφ α) (hc α) k)
    have hz : (fun y => F α y - φ α y) =ᵐ[volume.restrict (T α.val \ Φ α '' K α)] 0 := by
      have hmeas := (kEuclid_compact (I := I) α.val (hK α) (hsrc α)).measurableSet
      filter_upwards [chartPushed_ae_zero_off α.val u ((hsub α).trans (image_mono interior_subset)),
        ae_restrict_mem ((chartTargetEuclid_isOpen (I := I) α.val).measurableSet.diff hmeas)]
        with y hy hy'
      change F α y - φ α y = 0
      rw [image_eq_zero_of_notMem_tsupport (f := φ α) (fun h => hy'.2 (ht α h)), sub_zero]
      exact hy
    obtain ⟨hm, hb⟩ := (hj γ α).choose_spec.2 hmem hz
    exact ⟨hm, hb.trans (mul_le_mul_right (hd α) _)⟩
  let v := fun x => ∑ α ∈ S.attach, chartPullback I α.val (φ α) x
  refine ⟨v, contMDiff_finsetSum_chartPullback S.attach (fun α => α.val) φ
    (fun α _ => hφ α) (fun α _ => hc α) (fun α _ => (ht α).trans (hs α)), ?_⟩
  have heq : (fun x => u x - v x) = fun x => ∑ α ∈ S.attach, w α x := by
    funext x
    simp only [w, chartPullback_sub, Finset.sum_sub_distrib]
    have hu' := congrFun (fun_eq_finset_sum_chartPullback_chartPushed (I := I) u) x
    rw [← Finset.sum_attach] at hu'
    exact congrArg (· - v x) hu'
  rw [heq]
  refine (wkpNormChart_finset_sum_le (I := I) hp_one S.attach w
    (fun α _ γ => (hw γ α).1)).trans ?_
  refine (Estimates.sum_le_of_le_ofReal_mul S.attach _ B (ENNReal.ofReal δ)
    (fun α _ => hB α) ?_).trans ?_
  · intro α _
    rw [wkpNormChart_eq_finset_sum (I := I) k hp_one, ← Finset.sum_attach]
    exact Estimates.sum_le_of_le_ofReal_mul S.attach _ (C α) (ENNReal.ofReal δ)
      (fun γ _ => hC α γ) (fun γ _ => (hw γ.val α).2)
  · change ENNReal.ofReal L * ENNReal.ofReal δ ≤ _
    rw [← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    calc
      L * δ ≤ (L + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)

end Chart
end Sobolev
end Analysis
end DifferentialGeometry
