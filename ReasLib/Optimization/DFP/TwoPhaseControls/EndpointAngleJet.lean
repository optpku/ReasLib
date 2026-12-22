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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Geometry.Euclidean.Angle.Oriented.RightAngle
public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables
public import ReasLib.Optimization.DFP.TwoPhaseControls.GraphJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.EndpointAngleJet.SlowFirstRemainder
public import ReasLib.Optimization.DFP.TwoPhaseControls.EndpointAngleJet.SlowSecondSlopes.Closure
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.Observables

/-!
# Endpoint-gradient angle expansions along the slow graph

The first and second increments on the polynomial slow graph begin with
`-2 * ε ^ 2` and `-ε ^ 2`, respectively. The estimates `slowFirstRemainder`
and `slowSecondRemainder` also give the fifth- and sixth-order corrections
with a remainder of order seven. A perturbation of order five preserves
the leading term of either expansion.
-/

public section

open Filter
open scoped EuclideanSpace Topology

namespace DFP.TwoLeg.EndpointAngleJet

/-- A fifth-order perturbation of an endpoint angle preserves the expansion
through quadratic order. The reference angle has two correction terms and a
seventh-order remainder on the polynomial slow graph. -/
theorem leading_of_fifthOrder_perturbation {f g q : ℝ → ℝ} {a b : ℝ}
    (hperturb : (fun ε ↦ f ε - g ε) =O[𝓝 0] (fun ε ↦ ε ^ 5))
    (hexpansion : (fun ε ↦ g ε - (q ε - a * ε ^ 5 + b * ε ^ 6)) =O[𝓝 0]
      (fun ε ↦ ε ^ 7)) :
    (fun ε ↦ f ε - q ε) =o[𝓝 0] (fun ε ↦ ε ^ 2) := by
  have h25 : 2 < 5 := by norm_num
  have h26 : 2 < 6 := by norm_num
  have h27 : 2 < 7 := by norm_num
  have hdiff := hperturb.trans_isLittleO (Asymptotics.isLittleO_pow_pow h25)
  have hrem := hexpansion.trans_isLittleO (Asymptotics.isLittleO_pow_pow h27)
  have h5 : (fun ε : ℝ ↦ -a * ε ^ 5) =o[𝓝 0] (fun ε ↦ ε ^ 2) :=
    (Asymptotics.isLittleO_pow_pow h25).const_mul_left (-a)
  have h6 : (fun ε : ℝ ↦ b * ε ^ 6) =o[𝓝 0] (fun ε ↦ ε ^ 2) :=
    (Asymptotics.isLittleO_pow_pow h26).const_mul_left b
  apply (hdiff.add (hrem.add (h5.add h6))).congr_left
  intro ε
  ring

end DFP.TwoLeg.EndpointAngleJet
