/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Basic
import ReasLib.MeasureTheory.BorelSpace.Continuity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Measurability of the pullback of a metric

The point and both directions vary jointly. The map into the manifold need only be
continuous, since the differential is zero wherever the derivative does not exist.
-/

noncomputable section

open Bundle Manifold Filter Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def chartInner (g : SmoothRiemannianMetric I M) (p : M) (q : E × E × E) : ℝ :=
  g.inner ((extChartAt I p).symm q.1)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm q.1 q.2.1)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm q.1 q.2.2)

set_option backward.isDefEq.respectTransparency false in
private theorem continuousOn_chartInner (g : SmoothRiemannianMetric I M) (p : M) :
    ContinuousOn (chartInner g p) (Prod.fst ⁻¹' (extChartAt I p).target) := by
  have hs := isOpen_extChartAt_target (I := I) p
  have ht := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).continuousOn_tangentMapWithin
    (by simp) hs.uniqueMDiffOn
  have hd (v : E × E × E → E) (hv : Continuous v) :
      ContinuousOn (fun q : E × E × E ↦
        (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm q.1 (v q) :
          TotalSpace E (TangentSpace I : M → Type _)))
        (Prod.fst ⁻¹' (extChartAt I p).target) := by
    have hc : Continuous (fun q : E × E × E ↦
        (TotalSpace.mk' E q.1 (v q) : TangentBundle 𝓘(ℝ, E) E)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp (continuous_fst.prodMk hv)
    apply (ht.comp hc.continuousOn (fun _ hq ↦ hq)).congr
    intro q hq
    dsimp only [Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hq)]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (hd _ continuous_snd.fst).inner_bundle (hd _ continuous_snd.snd)

theorem mdifferentiableAt_iff_differentiableAt_extChartAt
    {u : V → M} {z : V} {p : M} (hu : ContinuousAt u z)
    (hp : u z ∈ (chartAt H p).source) :
    MDifferentiableAt 𝓘(ℝ, V) I u z ↔ DifferentiableAt ℝ (extChartAt I p ∘ u) z := by
  constructor
  · intro h
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt (I := I) hp).comp z h)
  intro h
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
    (extChartAt_target_mem_nhds' ((extChartAt I p).map_source (x := u z) (by rw [extChartAt_source]; exact hp)))).mdifferentiableAt (by simp)
  apply (hi.comp z h.mdifferentiableAt).congr_of_eventuallyEq
  filter_upwards [hu ((chartAt H p).open_source.mem_nhds hp)] with w hw
  exact ((extChartAt I p).left_inv (x := u w) (by rw [extChartAt_source]; exact hw)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem inner_mfderiv_eq_chart (g : SmoothRiemannianMetric I M)
    {u : V → M} {z : V} {p : M} (hu : ContinuousAt u z) (hp : u z ∈ (chartAt H p).source)
    (v w : V) :
    g.inner (u z) (mfderiv 𝓘(ℝ, V) I u z v) (mfderiv 𝓘(ℝ, V) I u z w) =
      chartInner g p (extChartAt I p (u z), fderiv ℝ (extChartAt I p ∘ u) z v,
        fderiv ℝ (extChartAt I p ∘ u) z w) := by
  have hiff := mdifferentiableAt_iff_differentiableAt_extChartAt (I := I) hu hp
  by_cases hd : MDifferentiableAt 𝓘(ℝ, V) I u z
  · have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
      (extChartAt_target_mem_nhds' ((extChartAt I p).map_source (x := u z) (by rw [extChartAt_source]; exact hp)))).mdifferentiableAt (by simp)
    have heq : ((extChartAt I p).symm ∘ (extChartAt I p ∘ u)) =ᶠ[𝓝 z] u := by
      filter_upwards [hu ((chartAt H p).open_source.mem_nhds hp)] with y hy
      exact (extChartAt I p).left_inv (x := u y) (by rw [extChartAt_source]; exact hy)
    have hderiv : mfderiv 𝓘(ℝ, V) I ((extChartAt I p).symm ∘ (extChartAt I p ∘ u)) z =
        mfderiv 𝓘(ℝ, V) I u z := heq.mfderiv_eq
    conv_lhs => rw [← hderiv, ← heq.eq_of_nhds]
    rw [mfderiv_comp z hi (hiff.mp hd).mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  · simp only [mfderiv_zero_of_not_mdifferentiableAt hd, chartInner,
      fderiv_zero_of_not_differentiableAt (mt hiff.mpr hd), zero_apply, map_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The pullback of a smooth metric by a continuous map is jointly measurable in
the base point and the two tangent vectors. -/
theorem measurable_inner_mfderiv (g : SmoothRiemannianMetric I M) {u : V → M}
    (hu : Continuous u) :
    Measurable (fun q : V × V × V ↦ g.inner (u q.1)
      (mfderiv 𝓘(ℝ, V) I u q.1 q.2.1) (mfderiv 𝓘(ℝ, V) I u q.1 q.2.2)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let U : M → Set (V × V × V) := fun p ↦ (u ∘ Prod.fst) ⁻¹' (chartAt H p).source
  refine measurable_of_open_cover _ U
    (fun p ↦ (chartAt H p).open_source.preimage (hu.comp continuous_fst))
    (fun q ↦ ⟨u q.1, mem_chart_source H _⟩) ?_
  intro p
  have hc : ContinuousOn (extChartAt I p ∘ (u ∘ Prod.fst)) (U p) :=
    (continuousOn_extChartAt p).comp (hu.comp continuous_fst).continuousOn (fun _ hz ↦ by rw [extChartAt_source]; exact hz)
  have hd (v : V × V × V → V) (hv : Measurable v) :
      Measurable (fun q : V × V × V ↦ fderiv ℝ (extChartAt I p ∘ u) q.1 (v q)) := by
    have heval : Continuous (fun w : (V →L[ℝ] E) × V ↦ w.1 w.2) :=
      continuous_fst.clm_apply continuous_snd
    exact heval.measurable.comp
      (((measurable_fderiv ℝ (extChartAt I p ∘ u)).comp measurable_fst).prodMk hv)
  have hm := (continuousOn_iff_continuous_domRestrict.mp hc).measurable.prodMk
    (((hd _ measurable_snd.fst).prodMk (hd _ measurable_snd.snd)).comp measurable_subtype_coe)
  have hmt := hm.subtype_mk
    (p := fun q : E × E × E ↦ q.1 ∈ (extChartAt I p).target)
    (h := fun z ↦ (extChartAt I p).map_source (by rw [extChartAt_source]; exact z.property))
  have h := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_chartInner g p)).measurable.comp hmt
  convert h using 1
  funext z
  exact inner_mfderiv_eq_chart g (p := p) hu.continuousAt z.property _ _

end DifferentialGeometry.Geometry
