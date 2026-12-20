/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Convex.Lipschitz.Piecewise
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz







noncomputable section

open Set Metric
open scoped Convex NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {V Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PseudoEMetricSpace Q]


theorem exists_sphere_point_on_segment {x y : V} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : r ≤ ‖y‖) :
    ∃ z ∈ segment ℝ x y, ‖z‖ = r := by
  let f : ℝ → ℝ := fun t => ‖AffineMap.lineMap x y t‖
  have hf : Continuous f := AffineMap.lineMap_continuous.norm
  have hr : r ∈ Icc (f 0) (f 1) := by simpa [f] using And.intro hx hy
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hf.continuousOn hr
  exact ⟨AffineMap.lineMap x y t, lineMap_mem_segment ℝ x y ht, htr⟩



theorem edist_add_edist_of_mem_segment {x y z : V} (h : z ∈ segment ℝ x y) :
    edist x z + edist z y = edist x y := by
  exact _root_.edist_add_edist_of_mem_segment h

theorem lipschitzOnWith_of_radial_pieces {f : V → Q} {S : Set V} {r : ℝ} {K : ℝ≥0}
    (hS : Convex ℝ S)
    (hin : LipschitzOnWith K f (S ∩ {z | ‖z‖ ≤ r}))
    (hout : LipschitzOnWith K f (S ∩ {z | r ≤ ‖z‖})) : LipschitzOnWith K f S := by
  exact LipschitzOnWith.of_isClosed_cover hS (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm) (fun x _ => le_total ‖x‖ r) hin hout

end DifferentialGeometry.Analysis
