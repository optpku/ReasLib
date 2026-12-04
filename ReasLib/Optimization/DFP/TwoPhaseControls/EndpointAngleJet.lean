/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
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

This module gives the expansions of the canonical real representatives of the
two endpoint-gradient angle increments along the polynomial slow graph. The
first and second increments begin with `-2 * ε ^ 2` and `-ε ^ 2`, respectively.
Both expansions give the fifth- and sixth-order corrections with a remainder
of order seven.
-/

public section

open Filter
open scoped EuclideanSpace Topology

namespace DFP.TwoLeg.EndpointAngleJet

/-- Along the slow-graph path, the canonical real lift of the first endpoint-gradient angle increment is
`-2 * ε ^ 2 - (122 / 5) * ε ^ 5 + (88 / 15) * ε ^ 6 + O(ε ^ 7)`. -/
theorem slowFirst :
    (fun ε : ℝ ↦
      (observableMap (slowGraphJetPath ε)).firstEndpointAngleIncrement.toReal -
        (-2 * ε ^ 2 - (122 / 5) * ε ^ 5 + (88 / 15) * ε ^ 6)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 7) := by
  exact slowFirstRemainder

/-- Along the slow-graph path, the canonical real lift of the second endpoint-gradient
angle increment is
`-ε ^ 2 - (104 / 5) * ε ^ 5 + (71 / 15) * ε ^ 6 + O(ε ^ 7)`. -/
theorem slowSecond :
    (fun ε : ℝ ↦
      (observableMap (slowGraphJetPath ε)).secondEndpointAngleIncrement.toReal -
        (-ε ^ 2 - (104 / 5) * ε ^ 5 + (71 / 15) * ε ^ 6)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 7) := by
  exact slowSecondRemainder

end DFP.TwoLeg.EndpointAngleJet
