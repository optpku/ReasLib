/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Upstream attribution: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md (formalization author).
Upstream source: https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/ReasLib/Optimization/DFP/TwoPhaseOrbit/EndpointPolarAngleLift/FrameAngle.lean
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointPolarAngleLift
public import ReasLib.Optimization.DFP.TwoPhaseOrbit.FrameAngle
import Mathlib.Tactic.Linarith

/-!
# Even endpoint-polar lifts relative to the accumulated frame angle

This file specializes the principal-branch theorem for canonical angle lifts to the
even endpoint subsequence of a two-phase DFP orbit.  Orbit geometry supplies only the
quotient relation and local smallness; the branch induction itself lives in
`Real.Angle.liftSequence_even_sub_eq_toReal_of_coe_of_mem_Ioc`.
-/

public section

noncomputable section

open scoped EuclideanSpace

namespace DFP.TwoPhaseOrbit

/-- If the initial low vector is the first standard basis vector, the initial
polar lift minus the initial frame angle is the principal angle from that low
vector to the radial displacement. -/
theorem endpointPolarLift_sub_frameAngle_zero
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2))
    (hinitial : (orbit.state 0).lowVector =
      EuclideanSpace.basisFun (Fin 2) ℝ 0) :
    orbit.endpointPolarAngleLift C 0 - orbit.frameAngle 0 =
      (EuclideanPlane.orientation.oangle (orbit.state 0).lowVector
        (orbit.endpoint 0 - C)).toReal := by
  -- At index zero, the recursive lift and frame angle are their principal values.
  rw [endpointPolarAngleLift_zero, frameAngle_zero, sub_zero]
  rw [endpointPolarAngle_def, hinitial]

/-- If the frame angle represents the direction of the nonzero low vector,
then at an even endpoint with nonzero radial displacement the polar lift minus
the frame angle represents the oriented angle from the low vector to that displacement. -/
theorem endpointPolarLift_sub_frameAngle_coe
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (hlow : (orbit.state j).lowVector ≠ 0)
    (hangle : EuclideanPlane.orientation.oangle
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) (orbit.state j).lowVector =
        (orbit.frameAngle j : Real.Angle))
    (hradial : orbit.endpoint (2 * j) - C ≠ 0) :
    ((orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j : ℝ) :
        Real.Angle) =
      EuclideanPlane.orientation.oangle (orbit.state j).lowVector
        (orbit.endpoint (2 * j) - C) := by
  -- Establish the nonzero standard basis required by the oriented-angle subtraction law.
  have hbasis : (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 := by
    intro hzero
    have hcoordinate := congrArg
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp [EuclideanSpace.basisFun_apply] at hcoordinate
  change (orbit.endpointPolarAngleLift C (2 * j) : Real.Angle) -
    (orbit.frameAngle j : Real.Angle) = _
  -- Rewrite the lift quotient and substitute the frame angle representation.
  rw [endpointPolarAngleLift_coe, endpointPolarAngle_def, ← hangle]
  exact EuclideanPlane.orientation.oangle_sub_left hbasis hlow hradial

/-- The initial
lift/frame difference is the physical initial correction angle. -/
private theorem endpointPolarLiftFrameBase
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2))
    (hinitial : (orbit.state 0).lowVector =
      EuclideanSpace.basisFun (Fin 2) ℝ 0) :
    orbit.endpointPolarAngleLift C 0 - orbit.frameAngle 0 =
      (EuclideanPlane.orientation.oangle (orbit.state 0).lowVector
        (orbit.endpoint 0 - C)).toReal := by
  rw [DFP.TwoPhaseOrbit.endpointPolarAngleLift_zero,
    DFP.TwoPhaseOrbit.frameAngle_zero, sub_zero,
    DFP.TwoPhaseOrbit.endpointPolarAngle_def, hinitial]

/-- An even
lift/frame quotient equals the oriented angle from the low vector to the endpoint. -/
private theorem endpointPolarLiftFrameQuotientAt
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2)) (j : ℕ)
    (hlow : (orbit.state j).lowVector ≠ 0)
    (hangle : EuclideanPlane.orientation.oangle
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) (orbit.state j).lowVector =
        (orbit.frameAngle j : Real.Angle))
    (hradial : orbit.endpoint (2 * j) - C ≠ 0) :
    ((orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j : ℝ) :
        Real.Angle) =
      EuclideanPlane.orientation.oangle (orbit.state j).lowVector
        (orbit.endpoint (2 * j) - C) := by
  have hbasis : (EuclideanSpace.basisFun (Fin 2) ℝ 0) ≠ 0 := by
    intro hzero
    have hcoordinate := congrArg
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp [EuclideanSpace.basisFun_apply] at hcoordinate
  rw [Real.Angle.coe_sub, DFP.TwoPhaseOrbit.endpointPolarAngleLift_coe,
    DFP.TwoPhaseOrbit.endpointPolarAngle_def, ← hangle]
  exact EuclideanPlane.orientation.oangle_sub_left hbasis hlow hradial

/-- If the initial low vector is the first basis vector and the frame angles
represent the nonzero low vectors, the polar lift minus the frame angle equals
the physical correction at zero and equals it modulo `2π` at every even
endpoint with nonzero radial displacement. -/
theorem endpointPolarLiftFrameQuotient
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2))
    (hinitial : (orbit.state 0).lowVector =
      EuclideanSpace.basisFun (Fin 2) ℝ 0)
    (hlow : ∀ j : ℕ, (orbit.state j).lowVector ≠ 0)
    (hangle : ∀ j : ℕ, EuclideanPlane.orientation.oangle
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) (orbit.state j).lowVector =
        (orbit.frameAngle j : Real.Angle))
    (hradial : ∀ k : ℕ, orbit.endpoint k - C ≠ 0) :
    (orbit.endpointPolarAngleLift C 0 - orbit.frameAngle 0 =
        (EuclideanPlane.orientation.oangle (orbit.state 0).lowVector
          (orbit.endpoint 0 - C)).toReal) ∧
      (∀ j : ℕ,
        ((orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j : ℝ) :
            Real.Angle) =
          EuclideanPlane.orientation.oangle (orbit.state j).lowVector
            (orbit.endpoint (2 * j) - C)) := by
  refine ⟨endpointPolarLiftFrameBase orbit C hinitial, ?_⟩
  intro j
  exact endpointPolarLiftFrameQuotientAt orbit C j (hlow j) (hangle j)
    (hradial (2 * j))

/-- At each even endpoint, the polar lift minus the accumulated frame angle is the
canonical real representative of the oriented angle from the low vector to the
radial displacement, provided the equality starts at zero, holds modulo `2π`
at every even endpoint, and each predicted correction lies in `(-π, π]`. -/
theorem endpointPolarAngleLift_sub_frameAngle_eq_toReal_of_mem_Ioc
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2))
    (hbase : orbit.endpointPolarAngleLift C 0 - orbit.frameAngle 0 =
      (EuclideanPlane.orientation.oangle (orbit.state 0).lowVector
        (orbit.endpoint 0 - C)).toReal)
    (hquot : ∀ j : ℕ,
      ((orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j : ℝ) :
          Real.Angle) =
        EuclideanPlane.orientation.oangle (orbit.state j).lowVector
          (orbit.endpoint (2 * j) - C))
    (hprincipal : ∀ j : ℕ,
      (EuclideanPlane.orientation.oangle (orbit.state j).lowVector
          (orbit.endpoint (2 * j) - C)).toReal +
          (orbit.endpointPolarAngle C (2 * j + 1) -
            orbit.endpointPolarAngle C (2 * j)).toReal +
          (orbit.endpointPolarAngle C ((2 * j + 1) + 1) -
            orbit.endpointPolarAngle C (2 * j + 1)).toReal -
          (orbit.frameAngle (j + 1) - orbit.frameAngle j) ∈
            Set.Ioc (-Real.pi) Real.pi) :
    ∀ j : ℕ,
      orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j =
        (EuclideanPlane.orientation.oangle (orbit.state j).lowVector
          (orbit.endpoint (2 * j) - C)).toReal := by
  rw [endpointPolarAngleLift_eq_liftSequence orbit C] at hbase hquot ⊢
  exact Real.Angle.liftSequence_even_sub_eq_toReal_of_coe_of_mem_Ioc
    (orbit.endpointPolarAngle C) orbit.frameAngle
    (fun j ↦ EuclideanPlane.orientation.oangle (orbit.state j).lowVector
      (orbit.endpoint (2 * j) - C)) hbase hquot hprincipal

/-- If the initial real equality and the quotient relation hold and the correction,
both intervening polar gaps, and the frame increment each have magnitude below
`π / 8`, the even endpoint-polar lift minus the accumulated frame angle is the
canonical real representative of the oriented angle from the low vector to the
radial displacement. -/
theorem endpointPolarAngleLift_sub_frameAngle_eq_toReal_of_small
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2))
    (hbase : orbit.endpointPolarAngleLift C 0 - orbit.frameAngle 0 =
      (EuclideanPlane.orientation.oangle (orbit.state 0).lowVector
        (orbit.endpoint 0 - C)).toReal)
    (hquot : ∀ j : ℕ,
      ((orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j : ℝ) :
          Real.Angle) =
        EuclideanPlane.orientation.oangle (orbit.state j).lowVector
          (orbit.endpoint (2 * j) - C))
    (hgap : ∀ k : ℕ,
      |(orbit.endpointPolarAngle C (k + 1) -
        orbit.endpointPolarAngle C k).toReal| < Real.pi / 8)
    (hframe : ∀ j : ℕ,
      |orbit.frameAngle (j + 1) - orbit.frameAngle j| < Real.pi / 8)
    (hcorr : ∀ j : ℕ,
      |(EuclideanPlane.orientation.oangle (orbit.state j).lowVector
        (orbit.endpoint (2 * j) - C)).toReal| < Real.pi / 8) :
    ∀ j : ℕ,
      orbit.endpointPolarAngleLift C (2 * j) - orbit.frameAngle j =
        (EuclideanPlane.orientation.oangle (orbit.state j).lowVector
          (orbit.endpoint (2 * j) - C)).toReal := by
  apply endpointPolarAngleLift_sub_frameAngle_eq_toReal_of_mem_Ioc
    orbit C hbase hquot
  intro j
  rcases abs_lt.mp (hcorr j) with ⟨haLower, haUpper⟩
  rcases abs_lt.mp (hgap (2 * j)) with ⟨hbLower, hbUpper⟩
  rcases abs_lt.mp (hgap (2 * j + 1)) with ⟨hcLower, hcUpper⟩
  rcases abs_lt.mp (hframe j) with ⟨hdLower, hdUpper⟩
  constructor <;> linarith [Real.pi_pos]

end DFP.TwoPhaseOrbit
