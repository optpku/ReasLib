/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointPolarAngle
public import ReasLib.Topology.Circle.AngleLift

/-!
# Real lifts of endpoint polar angles

The lift starts at the principal real representative of the first endpoint
polar angle and successively adds the principal representatives of the
angle gaps. Reducing the lift modulo `2π` recovers the original polar
angles. Any real representative of a gap in `(-π / 2, π / 2)` is equal to
the corresponding increment of the lift.
-/

public section

open scoped EuclideanSpace

namespace DFP.TwoPhaseOrbit

/-- The recursively unwrapped real lift of the endpoint polar angles about `C`. -/
noncomputable def endpointPolarAngleLift (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) : ℕ → ℝ :=
  Real.Angle.liftSequence (orbit.endpointPolarAngle C)

/-- The recursively unwrapped endpoint-polar angle is the canonical lift of the
quotient-valued endpoint-polar angle sequence. -/
theorem endpointPolarAngleLift_eq_liftSequence
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2)) :
    orbit.endpointPolarAngleLift C =
      Real.Angle.liftSequence (orbit.endpointPolarAngle C) := by
  rfl

/-- The endpoint polar-angle lift starts at the canonical representative of the zeroth angle. -/
theorem endpointPolarAngleLift_zero (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) :
    orbit.endpointPolarAngleLift C 0 = (orbit.endpointPolarAngle C 0).toReal := by
  exact Real.Angle.liftSequence_zero _

/-- The endpoint polar-angle lift advances by the canonical representative of the next angle gap. -/
theorem endpointPolarAngleLift_succ (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    orbit.endpointPolarAngleLift C (k + 1) = orbit.endpointPolarAngleLift C k +
      (orbit.endpointPolarAngle C (k + 1) - orbit.endpointPolarAngle C k).toReal := by
  exact Real.Angle.liftSequence_succ _ _

/-- Consecutive lifted values differ by the canonical real representative of the
quotient-angle gap. -/
theorem endpointPolarAngleLift_succ_sub (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    orbit.endpointPolarAngleLift C (k + 1) - orbit.endpointPolarAngleLift C k =
      (orbit.endpointPolarAngle C (k + 1) - orbit.endpointPolarAngle C k).toReal := by
  exact Real.Angle.liftSequence_succ_sub _ _

/-- Coercing an unwrapped endpoint polar angle recovers its quotient-valued angle. -/
theorem endpointPolarAngleLift_coe (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    (orbit.endpointPolarAngleLift C k : Real.Angle) = orbit.endpointPolarAngle C k := by
  exact Real.Angle.coe_liftSequence _ _

/-- In the local signed-angle interval, the recursive increment is the unique representative
of the corresponding quotient-valued endpoint-angle gap. -/
theorem endpointPolarAngleLift_succ_sub_unique (orbit : DFP.TwoPhaseOrbit)
    (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (δ : ℝ)
    (hδ : δ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (δ : Real.Angle) =
        orbit.endpointPolarAngle C (k + 1) - orbit.endpointPolarAngle C k ↔
      δ = orbit.endpointPolarAngleLift C (k + 1) - orbit.endpointPolarAngleLift C k := by
  rw [endpointPolarAngleLift_succ_sub]
  constructor
  · intro h
    have hre := congrArg Real.Angle.toReal h
    rw [Real.Angle.toReal_coe_eq_self_iff.mpr (by
      constructor <;> linarith [hδ.1, hδ.2, Real.pi_pos])] at hre
    exact hre
  · rintro rfl
    exact Real.Angle.coe_toReal _

end DFP.TwoPhaseOrbit
