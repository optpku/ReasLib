/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseControls/SecondLeg/MixedPathQuadraticGerm.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
public import ReasLib.Optimization.DFP.TwoPhaseControls.PhysicalDrift.AmplitudeSecondJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.TransverseCubicJet
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusSecondGradientScaleSubstitution
import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.FirstLegFactorTransport
import ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg.ResidualDataChartGerm

/-!
# Low-gradient germ along the cubic mixed path

Along `(ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3)`, the removable second-leg low gradient
factor equals the independent-radius low gradient coordinate evaluated at
`r = ε ^ 2`. Its quadratic germ in `ε` has coefficients `(1, 0, 0)`, so its
second scale derivative at zero vanishes.
-/

public section

namespace DFP.SecondLeg

open DFP.TwoLeg.Mixed

/-- Along the cubic mixed path with transverse coordinates `2 + p * ε ^ 3` and
`1 + h * ε ^ 3`, the removable second-leg low-gradient factor equals the low
coordinate of the independent-radius second gradient at radius `ε ^ 2`. -/
theorem lowGradientFactor_mixedPath_eq_independentRadius (ε p h : ℝ) :
    lowGradientFactor (ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3) =
      (independentRadiusSecondGradient ((ε, p, h), ε ^ 2)).1 := by
  rw [lowGradientFactor_eq_independentSecondGradientFactors,
    firstLeg_spectralFactors_eq_on_mixedPath, firstLeg_gradientFactors_eq_on_mixedPath,
    independentRadiusSecondGradient.eq_1]

/-- For every `p` and `h`, the second-leg low-gradient factor along the cubic mixed
path has quadratic germ `(1, 0, 0)` at zero. -/
theorem lowGradientFactor_mixedPath_hasQuadraticGerm (p h : ℝ) :
    HasQuadraticGerm
      (fun ε : ℝ ↦ lowGradientFactor (ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3))
      1 0 0 :=
  (independentRadiusSecondGradientLow_scale_quadraticGerm p h).congrFunction
    (fun ε ↦ lowGradientFactor_mixedPath_eq_independentRadius ε p h)

/-- The second scale derivative of the second-leg low-gradient factor along the cubic
mixed path vanishes at zero for every `p` and `h`. -/
theorem lowGradientFactor_mixedPath_secondDeriv_eq_zero (p h : ℝ) :
    iteratedDeriv 2
      (fun ε : ℝ ↦ lowGradientFactor (ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3)) 0 = 0 := by
  have hgerm := lowGradientFactor_mixedPath_hasQuadraticGerm p h
  have hpath : ContDiffAt ℝ 3
      (fun ε : ℝ ↦ (ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3)) 0 := by
    fun_prop
  have hbase : ContDiffAt ℝ 3 lowGradientFactor
      ((0, 2, 1) : ℝ × ℝ × ℝ) :=
    lowGradientFactor_analyticAt.contDiffAt
  have hpath_base :
      (0, 2 + p * (0 : ℝ) ^ 3, 1 + h * (0 : ℝ) ^ 3) =
        ((0, 2, 1) : ℝ × ℝ × ℝ) := by
    norm_num
  have hbase' : ContDiffAt ℝ 3 lowGradientFactor
      (0, 2 + p * (0 : ℝ) ^ 3, 1 + h * (0 : ℝ) ^ 3) := by
    rw [hpath_base]
    exact hbase
  have hcomp := hbase'.comp 0 hpath
  have hregular : ContDiffAt ℝ 3
      (fun ε : ℝ ↦ lowGradientFactor (ε, 2 + p * ε ^ 3, 1 + h * ε ^ 3)) 0 := by
    simpa only [Function.comp_def] using hcomp
  have hderiv := HasQuadraticGerm.iteratedDeriv_two_eq_of_contDiffAt hgerm hregular
  simpa using hderiv

end DFP.SecondLeg
