/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Convex.Lipschitz.Piecewise
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

section

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoEMetricSpace X]


theorem lipschitzWith_piecewise_closedBall_of_eqOn_sphere
    {p : E} {r : ℝ} {f g : E → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (closedBall p r))
    (hg : LipschitzOnWith L g {x | r ≤ dist x p})
    (heq : EqOn f g (sphere p r)) :
    letI : DecidablePred (· ∈ closedBall p r) := Classical.decPred _
    LipschitzWith (K + L) ((closedBall p r).piecewise f g) := by
  classical
  exact (LipschitzWith.piecewise_closedBall hf hg heq).weaken (max_le le_self_add le_add_self)

theorem lipschitzOnWith_piecewise_closedBall_of_eqOn_sphere
    {S : Set E} (hS : Convex ℝ S) {p : E} {r : ℝ} {f g : E → X} {K L : ℝ≥0}
    (hf : LipschitzOnWith K f (S ∩ closedBall p r))
    (hg : LipschitzOnWith L g (S ∩ {x | r ≤ dist x p}))
    (heq : EqOn f g (S ∩ sphere p r)) :
    letI : DecidablePred (· ∈ closedBall p r) := Classical.decPred _
    LipschitzOnWith (K + L) ((closedBall p r).piecewise f g) S := by
  classical
  exact (LipschitzOnWith.piecewise_closedBall hS hf hg heq).weaken (max_le le_self_add le_add_self)

end DifferentialGeometry.Analysis

end

end
