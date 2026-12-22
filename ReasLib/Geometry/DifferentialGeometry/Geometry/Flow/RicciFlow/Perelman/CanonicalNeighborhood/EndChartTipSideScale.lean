/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameterRefutation

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold I3 ∞ W] [SigmaCompactSpace W]

theorem endChartTipSideDiameterBound_false_of_scalarDistance_diverges
    {g : SmoothRiemannianMetric I3 W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (d : ℕ → ℝ) (hd : ∀ i, d i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto d Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (d i)) * d i ^ 2)
      Filter.atTop Filter.atTop) :
    ¬ EndChartTipSideDiameterBound g H ray d := by
  rintro ⟨L, hL, hbound⟩
  have hsmall := eventually_div_sqrt_lt_scale_of_scale_diverges
    (d := d) (s := fun i => metricScalarAt g (ray.point (d i)))
    (fun i => (hd i).1) hlarge hL (by norm_num : (0 : ℝ) < 3 / 4)
  have hpair := endChart_tipSide_pair_height_and_dist H ray d hd hzero hlarge
    (3 / 4) (by norm_num) (by norm_num)
  obtain ⟨i, ⟨⟨hp, hb⟩, hgood⟩, hlt⟩ :=
    (((hpair.and hbound).and (eventually_mem_tail g H ray d hd hzero)).and hsmall).exists
  let E := endChart g H (ray.point (d i)) hgood
  obtain ⟨hxle, hyeq, hdist⟩ := hp hgood E
  have hle := hb hgood E (ray.point ((1 - 3 / 4) * d i)) (ray.point (d i)) hxle hyeq.le
  exact (not_lt_of_ge (hdist.trans hle)) hlt

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
