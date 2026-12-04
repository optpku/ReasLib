/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit

/-!
# Endpoint gradients of a two-phase DFP orbit

The endpoint index interleaves the cycle boundaries and the intermediate
points after each first leg. `endpointGradient` combines their physical
gradients into one sequence. At index `2 * j` it is the gradient at the
start of cycle `j`, and at index `2 * j + 1` it is the gradient after that
cycle's first phase.
-/

public section

namespace DFP.TwoPhaseOrbit

/-- The physical gradient at endpoint `k` of a two-phase orbit, including both
cycle boundaries and intermediate first-leg endpoints. -/
noncomputable def endpointGradient (orbit : DFP.TwoPhaseOrbit) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  if k % 2 = 0 then
    (orbit.state (k / 2)).gradient
  else
    (orbit.state (k / 2)).middleGradient

/-- At an even endpoint, `endpointGradient` is the corresponding cycle-boundary
gradient. -/
@[simp]
theorem endpointGradient_even (orbit : DFP.TwoPhaseOrbit) (j : ℕ) :
    orbit.endpointGradient (2 * j) = (orbit.state j).gradient := by
  simp [endpointGradient]

/-- At an odd endpoint, `endpointGradient` is the corresponding intermediate
first-leg gradient. -/
@[simp]
theorem endpointGradient_odd (orbit : DFP.TwoPhaseOrbit) (j : ℕ) :
    orbit.endpointGradient (2 * j + 1) = (orbit.state j).middleGradient := by
  have hdiv : (2 * j + 1) / 2 = j := by
    omega
  simp [endpointGradient, hdiv]

end DFP.TwoPhaseOrbit
