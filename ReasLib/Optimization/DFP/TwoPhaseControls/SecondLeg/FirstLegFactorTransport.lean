/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import Mathlib.Tactic.Ring

/-!
# First-leg factor identities on the mixed path

At shape `2 + p * ε^3` and height `1 + h * ε^3`, the canceled first-leg spectral
and oriented-gradient factors equal their independent-radius counterparts at
base scale `ε` and radius `ε^2`. For fixed `p` and `h`, the pointwise identities
give equalities of functions of `ε`, so derivatives and germs can be transported
between the two representations.
-/

public section

namespace DFP.SecondLeg

open DFP.TwoLeg.Mixed

/-- The canceled first-leg spectral factors at shape `2 + p * ε ^ 3` and height
`1 + h * ε ^ 3` agree with the independent-radius spectral factors at base scale
`ε` and radius `ε ^ 2`. -/
theorem firstLeg_spectralFactors_eq_on_mixedPath
    (ε p h : ℝ) :
    DFP.FirstLeg.spectralFactors ε (2 + p * ε ^ 3) (1 + h * ε ^ 3) =
      independentRadiusFirstSpectral ((ε, p, h), ε ^ 2) := by
  unfold DFP.FirstLeg.spectralFactors independentRadiusFirstSpectral
  dsimp [independentRadiusFirstResiduals, independentRadiusFirstMetricTriple,
    independentFirstResiduals]
  ring_nf

/-- The canceled first-leg oriented-gradient factors at shape `2 + p * ε ^ 3` and
height `1 + h * ε ^ 3` agree with the independent-radius gradient factors at
base scale `ε` and radius `ε ^ 2`. -/
theorem firstLeg_gradientFactors_eq_on_mixedPath
    (ε p h : ℝ) :
    DFP.FirstLeg.gradientFactors ε (2 + p * ε ^ 3) (1 + h * ε ^ 3) =
      independentRadiusFirstGradient ((ε, p, h), ε ^ 2) := by
  unfold DFP.FirstLeg.gradientFactors independentRadiusFirstGradient
  dsimp [independentRadiusFirstResiduals, independentFirstResiduals,
    independentRadiusFirstGradientResiduals, independentFirstGradientResiduals,
    independentRadiusFirstMetricTriple]
  ring_nf

/-- For fixed `p` and `h`, the canceled and independent-radius spectral factors
give the same mixed-path function of `ε`, permitting rewriting in germs and derivatives. -/
theorem firstLeg_spectralFactors_mixedPath_eq
    (p h : ℝ) :
    (fun ε : ℝ ↦ DFP.FirstLeg.spectralFactors ε (2 + p * ε ^ 3) (1 + h * ε ^ 3)) =
      (fun ε : ℝ ↦ independentRadiusFirstSpectral ((ε, p, h), ε ^ 2)) := by
  funext ε
  exact firstLeg_spectralFactors_eq_on_mixedPath ε p h

/-- For fixed `p` and `h`, the canceled and independent-radius oriented-gradient
factors give the same mixed-path function of `ε`, permitting rewriting without
unfolding the residual formulas. -/
theorem firstLeg_gradientFactors_mixedPath_eq
    (p h : ℝ) :
    (fun ε : ℝ ↦ DFP.FirstLeg.gradientFactors ε (2 + p * ε ^ 3) (1 + h * ε ^ 3)) =
      (fun ε : ℝ ↦ independentRadiusFirstGradient ((ε, p, h), ε ^ 2)) := by
  funext ε
  exact firstLeg_gradientFactors_eq_on_mixedPath ε p h

end DFP.SecondLeg
