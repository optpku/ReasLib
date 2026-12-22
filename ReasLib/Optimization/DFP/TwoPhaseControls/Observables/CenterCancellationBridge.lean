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

public import ReasLib.Optimization.DFP.TwoPhaseControls.Observables.CenterSmoothness
import all ReasLib.Optimization.DFP.TwoPhaseControls.Observables.CenterSmoothness

/-!
# Public bridge to the canceled center-displacement formulas

This module exposes the neighborhood equalities used internally to remove the
two line-search singularities from the half- and full-cycle center observables.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.CenterCancellation

/-- Near the canceled base state, every full-center coordinate agrees with the
corresponding coordinate of the canceled full-center representative. -/
theorem fullCenterDisplacement_eventuallyEq_canceled (i : Fin 2) :
    (fun x : ℝ × ℝ × ℝ ↦
      (DFP.TwoLeg.observableMap x).fullCenterDisplacement i) =ᶠ[𝓝 (0, 2, 1)]
      (fun x ↦ canceledFullCenterDisplacement x i) := by
  filter_upwards [centerDisplacements_eventuallyEq_canceled] with x hx
  exact congrArg (fun y :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ y.2 i) hx

/-- Near the canceled base state, every half-center coordinate agrees with the
corresponding coordinate of the canceled half-center representative. -/
theorem halfCenterDisplacement_eventuallyEq_canceled (i : Fin 2) :
    (fun x : ℝ × ℝ × ℝ ↦
      (DFP.TwoLeg.observableMap x).halfCenterDisplacement i) =ᶠ[𝓝 (0, 2, 1)]
      (fun x ↦ canceledHalfCenterDisplacement x i) := by
  filter_upwards [centerDisplacements_eventuallyEq_canceled] with x hx
  exact congrArg (fun y :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ y.1 i) hx

end DFP.TwoLeg.CenterCancellation
