/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.LocalFormula
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.ChartLocalIbp
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import ReasLib.Geometry.Manifold.ContMDiff.TestFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_localDivergenceWithin_eq_of_interior_overlap_support
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source ∩ (chartAt H β).source)
    (hφ_int : tsupport φ ⊆ I.interior M) :
    ∫ x, localDivergenceWithin (I := I) g α X x * φ x
        ∂(chartLocalMeasure (I := I) g α) =
      ∫ x, localDivergenceWithin (I := I) g β X x * φ x
        ∂(chartLocalMeasure (I := I) g β) := by
  rw [chart_local_ibp_within g α X hφ hφ_compactSupport (hφ_support.trans inter_subset_left) hφ_int,
    chart_local_ibp_within g β X hφ hφ_compactSupport (hφ_support.trans inter_subset_right) hφ_int]
  congr 1
  exact integral_chartLocalMeasure_eq_of_support_in_overlap g α β fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun hy =>
      hx (hφ_support (tsupport_tangentSectionAction_subset_right X φ hy))

private theorem localDivergenceWithin_chart_invariance_of_isInteriorPoint [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M}
    (hx_α : x ∈ (chartAt H α).source)
    (hx_β : x ∈ (chartAt H β).source)
    (hx_int : x ∈ I.interior M) :
    localDivergenceWithin (I := I) g α X x = localDivergenceWithin (I := I) g β X x := by
  let U := (chartAt H α).source ∩ (chartAt H β).source ∩ I.interior M
  have ho : IsOpen U := ((chartAt H α).open_source.inter (chartAt H β).open_source).inter
    (I.isOpen_interior (n := ∞) (by simp))
  have ha : U ⊆ (chartAt H α).source := inter_subset_left.trans inter_subset_left
  have hb : U ⊆ (chartAt H β).source := inter_subset_left.trans inter_subset_right
  refine ((localDivergenceWithin_continuousOn g α X).mono ha).eqOn_of_integral_mul_contMDiff_eq
    (I := I) (n := ⊤) (μ := chartLocalMeasure g α)
    ((localDivergenceWithin_continuousOn g β X).mono hb) ho
    (fun _ hs hc => chartLocalMeasure_compact_lt_top g α hc (hs.trans ha))
    (fun _ hx _ hv => chartLocalMeasure_pos_of_mem_nhds g α (ha hx) hv)
    ?_ (show x ∈ U from ⟨⟨hx_α, hx_β⟩, hx_int⟩)
  intro φ hφ hc hs _
  have hsub := hs.trans (inter_subset_left (t := I.interior M))
  rw [integral_localDivergenceWithin_eq_of_interior_overlap_support g α β X
    hφ hc hsub (hs.trans inter_subset_right)]
  refine integral_chartLocalMeasure_eq_of_support_in_overlap g β α fun y hy => ?_
  rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ from fun h =>
    hy ⟨(hsub h).2, (hsub h).1⟩), mul_zero]

theorem localDivergenceWithin_chart_invariance
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (alpha beta : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (ha : x ∈ (chartAt H alpha).source) (hb : x ∈ (chartAt H beta).source) :
    localDivergenceWithin g alpha X x = localDivergenceWithin g beta X x := by
  have hca := (localDivergenceWithin_continuousOn g alpha X).continuousAt
    ((chartAt H alpha).open_source.mem_nhds ha)
  have hcb := (localDivergenceWithin_continuousOn g beta X).continuousAt
    ((chartAt H beta).open_source.mem_nhds hb)
  by_contra hne
  have hev := (hca.sub hcb).eventually_ne (sub_ne_zero.mpr hne)
  have hmem : {y | localDivergenceWithin g alpha X y - localDivergenceWithin g beta X y ≠ 0} ∩
      ((chartAt H alpha).source ∩ (chartAt H beta).source) ∈ 𝓝 x :=
    Filter.inter_mem hev (Filter.inter_mem
      ((chartAt H alpha).open_source.mem_nhds ha) ((chartAt H beta).open_source.mem_nhds hb))
  obtain ⟨y, hy, hyint⟩ := mem_closure_iff_nhds.mp (I.dense_interior (M := M) x) _ hmem
  exact hy.1 (sub_eq_zero.mpr (localDivergenceWithin_chart_invariance_of_isInteriorPoint g alpha beta X
    hy.2.1 hy.2.2 hyint))

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
