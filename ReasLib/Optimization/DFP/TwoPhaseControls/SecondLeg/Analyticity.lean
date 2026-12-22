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

public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
/-!
# Analyticity of the second-leg output coordinates

This file exposes the local real-analyticity interfaces needed to compose the canceled second-leg
formulas with parameter paths.  The distinguished point is `(ε, p, h) = (0, 2, 1)`.
-/

public section

noncomputable section

open Filter
open scoped Matrix Topology Nat ContDiff

namespace DFP.SecondLeg

/-- The first-leg low spectral coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstLowSpectralFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).1)
    (0, 2, 1) :=
  analyticAt_fst.comp DFP.FirstLeg.analyticAt_spectralFactors

/-- The first-leg high spectral coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstHighSpectralFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.spectralFactors x.1 x.2.1 x.2.2).2)
    (0, 2, 1) :=
  analyticAt_snd.comp DFP.FirstLeg.analyticAt_spectralFactors

/-- The first-leg low gradient coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstLowGradientFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).1)
    (0, 2, 1) :=
  analyticAt_fst.comp DFP.FirstLeg.analyticAt_gradientFactors

/-- The first-leg high gradient coordinate is real analytic at `(0, 2, 1)`. -/
private lemma firstHighGradientFactor_analyticAt : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ (DFP.FirstLeg.gradientFactors x.1 x.2.1 x.2.2).2)
    (0, 2, 1) :=
  analyticAt_snd.comp DFP.FirstLeg.analyticAt_gradientFactors

/-- Every entry of the canceled second-leg output metric is real analytic at the common base
point. -/
theorem outputMetricEntry_analyticAt (i j : Fin 2) : AnalyticAt ℝ
    (fun x : ℝ × ℝ × ℝ ↦ outputMetric x.1 x.2.1 x.2.2 i j) (0, 2, 1) := by
  have hε : AnalyticAt ℝ (fun x : ℝ × ℝ × ℝ ↦ x.1) (0, 2, 1) := analyticAt_fst
  have hL := firstLowSpectralFactor_analyticAt
  have hH := firstHighSpectralFactor_analyticAt
  have hQ := firstLowGradientFactor_analyticAt
  have hU := firstHighGradientFactor_analyticAt
  fin_cases i
  · fin_cases j
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [DFP.FirstLeg.spectralFactors_base,
        DFP.FirstLeg.gradientFactors_base]) [Prod.fst, Prod.snd]
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [DFP.FirstLeg.spectralFactors_base,
        DFP.FirstLeg.gradientFactors_base]) [Prod.fst, Prod.snd]
  · fin_cases j
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [DFP.FirstLeg.spectralFactors_base,
        DFP.FirstLeg.gradientFactors_base]) [Prod.fst, Prod.snd]
    · unfold outputMetric
      dsimp
      fun_prop (disch := norm_num [DFP.FirstLeg.spectralFactors_base,
        DFP.FirstLeg.gradientFactors_base]) [Prod.fst, Prod.snd]

/-- The complete pair of second-leg gradient coordinates in the canonical frame is real analytic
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

/-- The second-leg coordinate pair is `C^k` at the common base point for every order `k`. -/
@[fun_prop]
theorem coordinates_contDiffAt (k : ℕ∞ω) : ContDiffAt ℝ k
    (fun x : ℝ × ℝ × ℝ ↦ coordinates x.1 x.2.1 x.2.2) (0, 2, 1) :=
  coordinates_analyticAt.contDiffAt

end DFP.SecondLeg
