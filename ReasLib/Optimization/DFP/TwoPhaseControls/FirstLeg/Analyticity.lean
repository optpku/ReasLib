/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
/-!
# Analyticity of the first-leg output coordinates

This file exposes the local real-analyticity interfaces needed to compose the canceled first-leg
formulas with parameter paths.  The distinguished point is `(ε, p, h) = (0, 2, 1)`.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology Nat ContDiff

namespace DFP.FirstLeg

/-- The entries `(0, 0)`, `(0, 1)`, and `(1, 1)` of the canceled first-leg output
metric are jointly real analytic at `(0, 2, 1)`. -/
theorem outputMetricTriple_analyticAt :
    AnalyticAt ℝ
      (fun x : ℝ × ℝ × ℝ ↦
        (outputMetric x.1 x.2.1 x.2.2 0 0,
          outputMetric x.1 x.2.1 x.2.2 0 1,
          outputMetric x.1 x.2.1 x.2.2 1 1))
      (0, 2, 1) := by
  exact (outputMetricEntry_analyticAt 0 0).prod
    ((outputMetricEntry_analyticAt 0 1).prod
      (outputMetricEntry_analyticAt 1 1))

/-- The complete pair of first-leg gradient coordinates in the canonical frame is real analytic
at the common base point. -/
@[fun_prop]
theorem coordinates_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ coordinates x.1 x.2.1 x.2.2) (0, 2, 1) := by
  have hzero := ((frameEntry_analyticAt 0 0).mul
      (outputGradientEntry_analyticAt 0)).add
      ((frameEntry_analyticAt 1 0).mul (outputGradientEntry_analyticAt 1))
  have hone := ((frameEntry_analyticAt 0 1).mul
      (outputGradientEntry_analyticAt 0)).add
      ((frameEntry_analyticAt 1 1).mul (outputGradientEntry_analyticAt 1))
  have hp : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦
      (frame x.1 x.2.1 x.2.2 0 0 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 0 * outputGradient x.1 x.2.1 x.2.2 1,
        frame x.1 x.2.1 x.2.2 0 1 * outputGradient x.1 x.2.1 x.2.2 0 +
          frame x.1 x.2.1 x.2.2 1 1 * outputGradient x.1 x.2.1 x.2.2 1))
      (0, 2, 1) := hzero.prod hone
  apply hp.congr
  filter_upwards [] with x
  simp only [coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply]

/-- The first-leg coordinate pair is `C^k` at the common base point for every order `k`. -/
@[fun_prop]
theorem coordinates_contDiffAt (k : ℕ∞ω) : ContDiffAt ℝ k
    (fun x : ℝ × ℝ × ℝ ↦ coordinates x.1 x.2.1 x.2.2) (0, 2, 1) :=
  coordinates_analyticAt.contDiffAt

end DFP.FirstLeg
