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
public import ReasLib.Optimization.DFP.TwoPhaseControls.GraphJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables
public import ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.GermCongruence
public import ReasLib.Optimization.DFP.TwoPhaseControls.FrameAngleJet.SlowGraphSlope
import all ReasLib.Optimization.DFP.TwoPhaseControls.FlatSliceJets.GermCongruence
import all ReasLib.Geometry.Euclidean.Plane.SignedAngle
import all ReasLib.LinearAlgebra.Matrix.RealSymmetric2
import all ReasLib.Optimization.DFP.TwoPhaseControls.FirstLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.SecondLeg
import all ReasLib.Optimization.DFP.TwoPhaseControls.Observables

/-!
# Frame-angle expansion on the polynomial slow graph

The local real frame-angle increment of the two-leg DFP cycle along
`slowGraphJetPath` has quadratic coefficient `-3`, fifth-order coefficient
`-196 / 5`, and sixth-order coefficient `28 / 5`. The difference from this
polynomial is `O(ε ^ 7)` at zero.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg

/-- Along the polynomial slow-graph path, the local real cycle-frame increment is
`-3 * ε ^ 2 - (196 / 5) * ε ^ 5 + (28 / 5) * ε ^ 6 + O(ε ^ 7)`. -/
theorem slowGraphFrameAngleRemainder :
    (fun ε : ℝ ↦
      (observableMap (slowGraphJetPath ε)).frameAngleIncrement -
        (-3 * ε ^ 2 - (196 / 5) * ε ^ 5 + (28 / 5) * ε ^ 6)) =O[𝓝 0]
      (fun ε : ℝ ↦ ε ^ 7) :=
  slowGraphFrameAngleRemainder_of_relativeFrameSlope slowGraphRelativeFrameSlopeGerm

end DFP.TwoLeg
