/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.MeasurableDifferential
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Euclidean
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Distance.Infinitesimal
import ReasLib.Geometry.DifferentialGeometry.Topology.FiberBundle.Separation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Lipschitz.Smooth
import Mathlib.Geometry.Manifold.BumpFunction

noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

/-!
# Lipschitz maps into a Riemannian manifold

A compactly supported extension of a chart reduces almost everywhere
differentiability to Rademacher's theorem for the source vector space.
The target can use any boundaryless model.
-/

namespace DifferentialGeometry.Geometry

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] in
theorem continuous_of_riemannian_lipschitz {X : Type*} [PseudoEMetricSpace X]
    (g : SmoothRiemannianMetric I M) {u : X → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    Continuous u := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have hl : LipschitzWith C u := hu
  exact hl.continuous

set_option backward.isDefEq.respectTransparency false in

theorem sqrt_metric_mfderiv_le [I.Boundaryless]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (g : SmoothRiemannianMetric I M) {u : V → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {z : V} (hd : MDifferentiableAt 𝓘(ℝ, V) I u z) (w : V) :
    Real.sqrt (g.inner (u z) (mfderiv 𝓘(ℝ, V) I u z w)
      (mfderiv 𝓘(ℝ, V) I u z w)) ≤ C * ‖w‖ := by
  have h := metric_differential_le_of_edist_le (DifferentialGeometry.euclideanMetric (E := V)) g
    (u := id) (v := u) mdifferentiableAt_id hd (fun y => by
      simpa only [id_eq, DifferentialGeometry.riemannianEDistOf_euclideanMetric] using hu z y) w
  have hs : Real.sqrt ((DifferentialGeometry.euclideanMetric (E := V)).inner z
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (id : V → V) z w)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (id : V → V) z w)) = ‖w‖ := by
    rw [mfderiv_id]
    change Real.sqrt (inner ℝ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  exact h.trans_eq (congrArg (fun r : ℝ => (C : ℝ) * r) hs)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T3Space M]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [Measure.IsAddHaarMeasure μ]

theorem exists_open_ae_mdifferentiableAt_of_metric_lipschitz
    (g : SmoothRiemannianMetric I M) {u : V → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (z : V) : ∃ U : Set V, IsOpen U ∧ z ∈ U ∧
      ∀ᵐ w ∂μ, w ∈ U → MDifferentiableAt 𝓘(ℝ, V) I u w := by
  classical
  have huc := continuous_of_riemannian_lipschitz g hu
  let χ : SmoothBumpFunction I (u z) := Classical.choice inferInstance
  let F : M → E := fun p => χ p • (extChartAt I (u z)) p
  have hF : ContMDiff I 𝓘(ℝ, E) ∞ F := χ.contMDiff_smul contMDiffOn_extChartAt
  have hFc : HasCompactSupport F := χ.hasCompactSupport.smul_right
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hF.of_le (by simp)) hFc
  have hcomp : LipschitzWith (L * C) (F ∘ u) := by
    intro x y
    apply (hL (u x) (u y)).trans
    calc
      (L : ℝ≥0∞) * riemannianEDistOf g (u x) (u y) ≤
          (L : ℝ≥0∞) * ((C : ℝ≥0∞) * edist x y) := by gcongr; exact hu x y
      _ = (↑(L * C) : ℝ≥0∞) * edist x y := by simp only [ENNReal.coe_mul, mul_assoc]
  have hlocal : ∀ᶠ w in 𝓝 z,
      χ (u w) = 1 ∧ u w ∈ (chartAt H (u z)).source :=
    (huc.continuousAt.eventually χ.eventuallyEq_one).and
      (huc.continuousAt ((chartAt H (u z)).open_source.mem_nhds (mem_chart_source H (u z))))
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hlocal
  refine ⟨U, hUopen, hzU, ?_⟩
  filter_upwards [hcomp.ae_differentiableAt] with w hw
  intro hwU
  have heq : ((extChartAt I (u z)) ∘ u) =ᶠ[𝓝 w] (F ∘ u) := by
    filter_upwards [hUopen.mem_nhds hwU] with y hy
    simp only [Function.comp_apply, F, (hUsub hy).1, one_smul]
  have hchart := hw.congr_of_eventuallyEq heq
  exact (mdifferentiableAt_iff_differentiableAt_extChartAt
    (I := I) (p := u z) huc.continuousAt (hUsub hwU).2).mpr hchart

theorem ae_mdifferentiableAt_of_metric_lipschitz
    (g : SmoothRiemannianMetric I M) {u : V → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    ∀ᵐ z ∂μ, MDifferentiableAt 𝓘(ℝ, V) I u z := by
  classical
  choose U hUopen hzU hd using exists_open_ae_mdifferentiableAt_of_metric_lipschitz (μ := μ) g hu
  have hcover : (univ : Set V) ⊆ ⋃ z, U z := by
    intro z _
    exact mem_iUnion.mpr ⟨z, hzU z⟩
  obtain ⟨r, hr, hrc⟩ := isLindelof_univ.elim_countable_subcover U hUopen hcover
  let : Countable r := hr.to_subtype
  have ha : ∀ᵐ z ∂μ, ∀ i : r, z ∈ U i → MDifferentiableAt 𝓘(ℝ, V) I u z :=
    (ae_all_iff).mpr (fun i => hd i)
  filter_upwards [ha] with z hz
  obtain ⟨i, hir, hzi⟩ := mem_iUnion₂.mp (hrc (mem_univ z))
  exact hz ⟨i, hir⟩ hzi

end DifferentialGeometry.Geometry
