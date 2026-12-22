/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.WithBoundary.Embedding.MorreyManifold
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Compactness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.LocalFormula

/-!
# Interior-supported compactness on manifolds with boundary

The local extension controls the Euclidean norm on each ball. All balls use
the same subsequence, and the global Cauchy criterion is the one for the
Riemannian atlas, with no boundarylessness assumption.
-/

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem allChartsInteriorSupport_of_tsupport_subset_interior
    {u : M → ℝ}
    (hu : tsupport u ⊆ (modelWithCornersEuclideanHalfSpace n).interior M) :
    AllChartsInteriorSupport (n := n) (M := M) u := by
  intro α
  unfold chartSmoothExtInteriorSupport
  rintro y ⟨x, hx, rfl⟩
  have hx_pou : x ∈ tsupport
      ((DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) : M → ℝ) :=
    tsupport_mul_subset_left hx
  have hx_src : x ∈ (chartAt (EuclideanHalfSpace n) α).source :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M α hx_pou
  have hx_u : x ∈ tsupport u := tsupport_mul_subset_right hx
  have hy_int : extChartAt I_hs α x ∈ interior (extChartAt I_hs α).target :=
    DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.extChartAt_mem_interior_target_of_isInteriorPoint
      α hx_src (hu hx_u)
  have hy_range : extChartAt I_hs α x ∈ interior (Set.range I_hs) :=
    interior_mono (extChartAt_target_subset_range α) hy_int
  rwa [interior_range_modelWithCornersEuclideanHalfSpace] at hy_range

private lemma exists_diagonal_chart_rellich_subseq
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (hu_int : ∀ k,
      tsupport (u k) ⊆ (modelWithCornersEuclideanHalfSpace n).interior M)
    {C : ℝ}
    (hu_bdd : ∀ k, wkpNormChart (n := n) (M := M) 1 2 (u k) ≤ ENNReal.ofReal C)
    (S : Finset M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ α ∈ S,
        ∃ R : ℝ, 0 < R ∧
          (∀ k, tsupport
            (chartSmoothExt (n := n) (M := M) α
              (fun x : M =>
                (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                  : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)) ⊆
            Metric.ball (0 : EuN) R) ∧
          ∃ w : EuN → ℝ, TendstoInLp 2 (volume.restrict (Metric.ball (0 : EuN) R))
            (fun k => chartSmoothExt (n := n) (M := M) α
              (fun x : M => (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
                : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x)) w := by
  classical
  choose R hR hcontrol using fun α : S =>
    exists_chart_smooth_extension_sobolev_control (n := n) (M := M) g (α : M)
  let v (α : S) (k : ℕ) : EuN → ℝ :=
    chartSmoothExt (n := n) (M := M) α.val (fun x : M =>
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α.val
        : C^∞⟮I_hs, M; ℝ⟯) x * u k x)
  have hv (α : S) (k : ℕ) := hcontrol α (q := 2) (by norm_num) (hu_smooth k)
    (allChartsInteriorSupport_of_tsupport_subset_interior (n := n) (M := M) (hu_int k))
  obtain ⟨φ, w, hφ, hw, ht⟩ := exists_diagonal_extraction_lp
    (s := v) (μ := fun α => volume.restrict (Metric.ball (0 : EuN) (R α))) (p := 2) (by
      intro α ψ _
      exact rellich_kondrachov_W01p_seq_smooth
        (u := fun k => v α (ψ k)) (R := C) Metric.isOpen_ball Metric.isBounded_ball
        (by norm_num) (by norm_num)
        (fun k => (hv α (ψ k)).1) (fun k => (hv α (ψ k)).2.1)
        (fun k => (hv α (ψ k)).2.2.1)
        (fun k => (hv α (ψ k)).2.2.2.1.trans (hu_bdd _))
        (fun k => (hv α (ψ k)).2.2.2.2.1.trans (hu_bdd _)))
  refine ⟨φ, hφ, fun α hα => ?_⟩
  let a : S := ⟨α, hα⟩
  refine ⟨R a, hR a, fun k => (hv a (φ k)).2.2.1, w a,
    tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun k => ?_, hw a, ht a⟩⟩
  exact ((hv a (φ k)).1.continuous.memLp_of_hasCompactSupport (hv a (φ k)).2.1).restrict _

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
protected lemma Internal.chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
    (α : M) (f : M → ℝ) :
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
        (I := I_hs) (M := M) α f =
      fun y => chartSmoothExt (n := n) (M := M) α f
        ((toEuclidean (E := EuN)).symm y) := by
  classical
  funext y
  have hy_iff : y ∈ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I_hs) (M := M) α ↔
      (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target := by
    unfold DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨(toEuclidean (E := EuN)).symm y, hy,
        (toEuclidean (E := EuN)).apply_symm_apply y⟩
  by_cases hy : (toEuclidean (E := EuN)).symm y ∈ (extChartAt I_hs α).target
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I_hs) (M := M) α f (hy_iff.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_left hy]
  · rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_notMem
      (I := I_hs) (M := M) α f (hy_iff.not.mpr hy)]
    unfold chartSmoothExt
    rw [ite_eq_right hy]

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma exists_eLpNorm_chartPushedRaw_le_const_mul_chartSmoothExt
    (α : M) :
    ∃ A : ℝ≥0∞, 0 < A ∧ A ≠ ⊤ ∧
      ∀ (f : M → ℝ) {R : ℝ},
        tsupport (chartSmoothExt (n := n) (M := M) α f) ⊆
            Metric.ball (0 : EuN) R →
          eLpNorm
              (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
                (I := I_hs) (M := M) α f)
              2
              ((volume : Measure
                (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))).restrict
                (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
                  (I := I_hs) (M := M) α)) ≤
            A * eLpNorm (chartSmoothExt (n := n) (M := M) α f) 2
              (volume.restrict (Metric.ball (0 : EuN) R)) := by
  classical
  let e : EuN ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) :=
    toEuclidean (E := EuN)
  let μe : Measure EuN := Measure.map
    (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)
    (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))))
  let c : ℝ≥0 := Measure.addHaarScalarFactor μe (volume : Measure EuN)
  let A : ℝ≥0∞ := ↑(c ^ (2 : ℝ≥0∞).toReal⁻¹)
  have hc : c ≠ 0 := by
    exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      μe (volume : Measure EuN)).ne'
  have hc_pos : 0 < c := bot_lt_iff_ne_bot.mpr hc
  have hμe : μe = c • (volume : Measure EuN) :=
    Measure.isAddLeftInvariant_eq_smul μe (volume : Measure EuN)
  refine ⟨A, ?_, by simp [A], ?_⟩
  · simp only [A, ENNReal.coe_pos]
    positivity
  intro f R hsupp
  let raw : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw
      (I := I_hs) (M := M) α f
  let ext : EuN → ℝ := chartSmoothExt (n := n) (M := M) α f
  have hraw : raw = fun y => ext (e.symm y) := by
    exact Internal.chartPushedRaw_eq_chartSmoothExt_comp_toEuclidean_symm
      (n := n) (M := M) α f
  have he : MeasurableEmbedding (e.symm :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN) :=
    e.symm.toHomeomorph.measurableEmbedding
  have hfull : eLpNorm raw 2
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))) =
      eLpNorm ext 2 μe := by
    rw [hraw]
    change eLpNorm (ext ∘ (e.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))) =
      eLpNorm ext 2 (Measure.map
        (e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN)
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))))
    exact (MeasurableEmbedding.eLpNorm_map_measure
        (μ := (volume : Measure
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)))))
        (f := (e.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN)) → EuN))
        (g := ext) (p := (2 : ℝ≥0∞)) he).symm
  have hrestrict : eLpNorm ext 2 (volume : Measure EuN) =
      eLpNorm ext 2 (volume.restrict (Metric.ball (0 : EuN) R)) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
      Set.indicator_eq_self.mpr (fun _ hx => hsupp (subset_tsupport _ hx))]
  refine (eLpNorm_mono_measure raw Measure.restrict_le_self).trans ?_
  rw [hfull, hμe, eLpNorm_smul_measure_of_ne_zero' hc, hrestrict]
  rfl

omit [IsManifold I_hs ∞ M] [T2Space M] [CompactSpace M] in
private lemma chartSmoothExt_sub (α : M) (f h : M → ℝ) :
    chartSmoothExt (n := n) (M := M) α (fun x => f x - h x) =
      fun z => chartSmoothExt (n := n) (M := M) α f z -
        chartSmoothExt (n := n) (M := M) α h z := by
  classical
  funext z
  unfold chartSmoothExt
  split_ifs <;> ring

theorem rellich_kondrachov_chart_seq_of_tsupport_subset_interior
    (g : DifferentialGeometry.SmoothRiemannianMetric I_hs M)
    {u : ℕ → M → ℝ}
    (hu_smooth : ∀ k, ContMDiff I_hs 𝓘(ℝ, ℝ) ∞ (u k))
    (hu_int : ∀ k,
      tsupport (u k) ⊆ (modelWithCornersEuclideanHalfSpace n).interior M)
    {C : ℝ}
    (hu_bdd : ∀ k, wkpNormChart (n := n) (M := M) 1 2 (u k) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u_lim : M → ℝ,
        MemLp u_lim 2
          (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
            (I := I_hs) (M := M) g) ∧
        Tendsto
          (fun k => eLpNorm (fun x => u (φ k) x - u_lim x) 2
            (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
              (I := I_hs) (M := M) g))
          atTop (𝓝 0) := by
  classical
  let μg : Measure M :=
    DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I_hs) g
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
  let _ : IsFiniteMeasure μg :=
    DifferentialGeometry.Integral.Measure.riemannianMeasure_isFiniteMeasure_of_compactSpace
      (I := I_hs) (M := M) g
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M)
      (DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I_hs M)
  let S : Finset M :=
    DifferentialGeometry.Integral.Measure.chartAtlasPOUFinset (I := I_hs) (M := M)
  rcases exists_diagonal_chart_rellich_subseq
      (n := n) (M := M) g hu_smooth hu_int hu_bdd S with
    ⟨φ, hφ, hcharts⟩
  let fSeq : ℕ → M → ℝ := fun k => u (φ k)
  have hf_memLp : ∀ k, MemLp (fSeq k) 2 μg := by
    intro k
    exact (hu_smooth (φ k)).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨v, hv⟩ := Chart.exists_tendstoInLp_of_chartPushedRaw_cauchy g (p := 2)
    (by norm_num) (u := fSeq) (fun k => (hu_smooth (φ k)).continuous.measurable)
    hf_memLp (by
      intro α hα
      obtain ⟨R, _, hs, _, ht⟩ := hcharts α hα
      obtain ⟨A, _, hA, hbound⟩ :=
        exists_eLpNorm_chartPushedRaw_le_const_mul_chartSmoothExt (n := n) (M := M) α
      have hright := ENNReal.Tendsto.const_mul (a := A) ht.tendsto_eLpNorm_sub_pair (Or.inr hA)
      rw [mul_zero] at hright
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
        (fun _ => zero_le) ?_
      intro jk
      let f (k : ℕ) (x : M) := (DifferentialGeometry.Integral.Measure.chartAtlasPOU I_hs M α
        : C^∞⟮I_hs, M; ℝ⟯) x * u (φ k) x
      have hsub : tsupport (chartSmoothExt (n := n) (M := M) α
          (fun x => f jk.1 x - f jk.2 x)) ⊆ Metric.ball (0 : EuN) R := by
        rw [chartSmoothExt_sub]
        exact (tsupport_sub _ _).trans (union_subset (hs _) (hs _))
      have h := hbound _ hsub
      rw [chartSmoothExt_sub] at h
      simp_rw [mul_sub]
      exact h)
  rw [DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_def]
  exact ⟨φ, hφ, v, hv.memLp, hv.tendsto_eLpNorm⟩

end WithBoundary
end Sobolev
end Analysis
end DifferentialGeometry

end
