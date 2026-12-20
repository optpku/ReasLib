/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Regularity

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace DeTurckVFSmoothnessKeystone

open Set Function

omit [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[deprecated_arg h_gram0 _h_gram0 (since := "2026-12-15")]
theorem deturck_vf_chartFrame_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ)
    (_h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k (chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) ∧
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          fderiv ℝ (fun w : E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k w) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  have h (α : M) : ChartGramJetContinuousOn (I := I) (fun q : ℝ × E => g_DT q.1)
      α Prod.snd (Icc 0 T ×ˢ interior (extChartAt I α).target) := by
    have hc (i j) (k : ℕ) (hk : k ≤ 2) :
        ContinuousOn (fun q : ℝ × E => iteratedFDeriv ℝ k (chartGramOnE (g_DT q.1) α i j) q.2)
          (Icc 0 T ×ˢ interior (extChartAt I α).target) :=
      continuousOn_of_comp_prod_extChartAt (I := I) (α := α) (hC2 α i j k hk)
    exact ChartGramJetContinuousOn.of_iteratedFDeriv (fun _ hp => hp.2)
      (fun i j => hc i j 0 (by decide)) (fun i j => hc i j 1 (by decide))
      (fun i j => hc i j 2 (by decide))
  have hb (α : M) := ChartGramJetContinuousOn.const g_bg continuousOn_snd (h α).mem
  exact ⟨fun α => (h α).deTurck (hb α), fun α => (h α).fderivDeTurck (hb α)⟩

end DeTurckVFSmoothnessKeystone

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_vf_joint_smoothness
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gDT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  refine deTurckVF_contMDiffOn_of_chartGram g_DT g_bg ?_
  intro α i j
  have h := DifferentialGeometry.Tensor.Coordinates.contDiffOn_comp_prod_extChartAt_symm (I := I) α
    ((h_gDT α i j).mono (Set.prod_mono_right (Set.subset_univ _)))
  refine (h.mono (Set.prod_mono_right interior_subset)).congr ?_
  intro q hq
  rw [(extChartAt I α).right_inv (interior_subset hq.2)]

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deturck_vf_continuous_up_to_zero
    (g₀ : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ (α : M) (l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ (α : M) (m l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_frame : ∀ (α : M) (p : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun x : M =>
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x : E))
        (chartLeviCivitaGoodSet (I := I) α)) :
    (ContinuousOn (fun q : ℝ × M => (deTurckVF (I := I) (g_DT q.1) g₀ q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    ∧ (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun q : ℝ × E =>
          fderiv ℝ (fun y : E =>
            DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2)
          (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  have h (α : M) : ChartGramJetContinuousOn (I := I) (fun q : ℝ × E => g_DT q.1)
      α Prod.snd (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :=
    ⟨fun _ hq => hq.2, h_gram0 α, h_partial α, h_partial2 α⟩
  have hb (α : M) := ChartGramJetContinuousOn.const g₀ continuousOn_snd (h α).mem
  refine ⟨?_, fun α k => (h α).fderivDeTurck (hb α) k⟩
  refine continuousOn_of_locally_continuousOn ?_
  intro q _
  let α := q.2
  refine ⟨Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α,
    isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α),
    ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet α⟩, ?_⟩
  let U := (Set.Icc 0 T ×ˢ (Set.univ : Set M)) ∩ (Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α)
  have hU : U ⊆ Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
    fun _ hp => ⟨hp.1.1, hp.2.2⟩
  refine ContinuousOn.congr ?_ fun p hp =>
    deTurckVF_apply_eq_chartDeTurckVFComp_sum (g_DT p.1) g₀ α (hU hp).2
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (((h α).deTurck (hb α) k).comp (contMDiffOn_prod_extChartAt hU).continuousOn
    (mapsTo_prod_extChartAt hU)).smul ((h_frame α k).comp continuousOn_snd fun _ hp => hp.2.2)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_solution_joint_smooth
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2
        (deTurckVF (I := I) (g_DT q.1) (g_DT 0) q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) :=
  deturck_vf_joint_smoothness (I := I) (g_DT 0) g_DT T h_smooth

end DifferentialGeometry.PDE.RicciFlow
