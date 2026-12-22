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

public import ReasLib.Optimization.DFP.TwoPhaseControls.EndpointAngleJet
public import ReasLib.Optimization.DFP.TwoPhaseControls.StateMap
import ReasLib.Optimization.DFP.TwoPhaseControls.Observables.EndpointAngleSmoothness
import ReasLib.Optimization.DFP.TwoPhaseControls.GraphJet.Stability

/-!
# Leading endpoint angles on perturbed slow graphs

Local smoothness of the real angle observables makes fifth-order perturbations
of the slow-graph coordinates produce fifth-order errors in the angle increments.
The two increments therefore retain their respective quadratic terms,
`-2 * ε ^ 2` and `-ε ^ 2`, with remainders of little-o of `ε ^ 2`.
The module also states these expansions for graphs invariant under the two-leg
state map and having the prescribed coordinate jets.
-/

public section

open Filter
open scoped Topology

namespace DFP.TwoLeg.EndpointAngleJet

/-- For coordinate germs with the prescribed slow-graph jets, the first canonical real
endpoint-gradient angle increment is `-2 * ε ^ 2 + o(ε ^ 2)`. -/
theorem firstLeadingOfGraphJets (p h : ℝ → ℝ)
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5)) :
    (fun ε : ℝ ↦
      (observableMap (ε, p ε, h ε)).firstEndpointAngleIncrement.toReal -
        (-2 * ε ^ 2)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have hsmooth : ContDiffAt ℝ 1
      (fun x : ℝ × ℝ × ℝ ↦
        (observableMap x).firstEndpointAngleIncrement.toReal)
      ((0, 2, 1) : ℝ × ℝ × ℝ) :=
    DFP.TwoLeg.firstEndpointAngleIncrement_toReal_contDiffAt 1
  have hstability := Internal.smoothFactorStabilityUnderGraphJets
    (fun x : ℝ × ℝ × ℝ ↦
      (observableMap x).firstEndpointAngleIncrement.toReal)
    hsmooth p h h_pJet h_hJet
  exact leading_of_fifthOrder_perturbation (q := fun ε ↦ -2 * ε ^ 2)
    (a := 122 / 5) (b := 88 / 15) hstability slowFirstRemainder

/-- For coordinate germs with the prescribed slow-graph jets, the second canonical real
endpoint-gradient angle increment is `-ε ^ 2 + o(ε ^ 2)`. -/
theorem secondLeadingOfGraphJets (p h : ℝ → ℝ)
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5)) :
    (fun ε : ℝ ↦
      (observableMap (ε, p ε, h ε)).secondEndpointAngleIncrement.toReal -
        (-(ε ^ 2))) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
  have hsmooth : ContDiffAt ℝ 1
      (fun x : ℝ × ℝ × ℝ ↦
        (observableMap x).secondEndpointAngleIncrement.toReal)
      ((0, 2, 1) : ℝ × ℝ × ℝ) :=
    DFP.TwoLeg.secondEndpointAngleIncrement_toReal_contDiffAt 1
  have hstability := Internal.smoothFactorStabilityUnderGraphJets
    (fun x : ℝ × ℝ × ℝ ↦
      (observableMap x).secondEndpointAngleIncrement.toReal)
    hsmooth p h h_pJet h_hJet
  exact leading_of_fifthOrder_perturbation (q := fun ε ↦ -(ε ^ 2))
    (a := 104 / 5) (b := 71 / 15) hstability slowSecondRemainder

/-- On a slow curve invariant near zero under the two-leg state map, whose coordinates
`p` and `h` have the prescribed shape jets with fifth-order errors, the canonical real lift
of the first within-cycle endpoint-gradient angle increment is `-2 * ε ^ 2 + o(ε ^ 2)`. -/
theorem firstLeadingOnInvariantGraph (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5)) :
    (fun ε : ℝ ↦
      (DFP.TwoLeg.observableMap (ε, p ε, h ε)).firstEndpointAngleIncrement.toReal -
        (-2 * ε ^ 2)) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
  firstLeadingOfGraphJets p h h_pJet h_hJet

/-- On a slow curve invariant near zero under the two-leg state map, whose coordinates
`p` and `h` have the prescribed shape jets with fifth-order errors, the canonical real lift
of the second within-cycle endpoint-gradient angle increment is `-ε ^ 2 + o(ε ^ 2)`. -/
theorem secondLeadingOnInvariantGraph (p h : ℝ → ℝ)
    (h_invariant :
      (fun ε ↦ DFP.TwoLeg.stateMap (ε, p ε, h ε)) =ᶠ[𝓝 0]
        (fun ε ↦
          let ε' := (DFP.TwoLeg.stateMap (ε, p ε, h ε)).1
          (ε', p ε', h ε')))
    (h_pJet :
      (fun ε : ℝ ↦ p ε - (2 + (198 / 5) * ε ^ 3 - (9 / 5) * ε ^ 4)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5))
    (h_hJet :
      (fun ε : ℝ ↦ h ε - (1 + 8 * ε ^ 3)) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 5)) :
    (fun ε : ℝ ↦
      (DFP.TwoLeg.observableMap (ε, p ε, h ε)).secondEndpointAngleIncrement.toReal -
        (-(ε ^ 2))) =o[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) :=
  secondLeadingOfGraphJets p h h_pJet h_hJet

end DFP.TwoLeg.EndpointAngleJet
