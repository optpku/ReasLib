/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseOrbit.EndpointCorrection
public import ReasLib.Geometry.Euclidean.Plane.Rotation
import ReasLib.Geometry.Euclidean.Angle.Oriented.Perturbation

/-!
# Angular error from DFP endpoint gradient corrections

The endpoint correction measures the difference between the encoded gradient
and the radial displacement from a reference center. If both vectors have
norm at least `ρ > 0` and the correction has norm at most `K`, the absolute
principal angle from gradient to displacement is at most `π * K / ρ`. A
correction bounded by `K * ρ ^ 4` thus gives a cubic angular bound in `ρ`.
-/

public section

open scoped EuclideanSpace

namespace DFP.TwoPhaseOrbit

/-- If the endpoint gradient and the displacement from the reference center both have norm
at least `rho > 0`, a correction norm at most `K` bounds the absolute value of the real
representative of the standard oriented angle from gradient to displacement by `π * K / rho`. -/
theorem abs_toReal_endpoint_oangle_le_of_correction
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (rho K : ℝ) (hrho : 0 < rho)
    (hgradient : rho ≤ ‖orbit.endpointGradient k‖)
    (hradial : rho ≤ ‖orbit.endpoint k - C‖)
    (hcorrection : ‖orbit.endpointCorrection C k‖ ≤ K) :
    |(EuclideanPlane.orientation.oangle (orbit.endpointGradient k)
        (orbit.endpoint k - C)).toReal| ≤ Real.pi * K / rho := by
  apply Orientation.abs_toReal_oangle_le_of_norm_perturbation
    EuclideanPlane.orientation (orbit.endpointGradient k)
      (orbit.endpoint k - C) rho K hrho hgradient hradial
  calc
    ‖(orbit.endpoint k - C) - orbit.endpointGradient k‖ =
        ‖orbit.endpointCorrection C k‖ :=
      norm_endpoint_sub_center_sub_gradient orbit C k
    _ ≤ K := hcorrection

/-- If the endpoint gradient and the displacement from the reference center both have norm
at least `rho > 0`, a correction norm at most `K * rho ^ 4` bounds the absolute value of the
real representative of the standard oriented angle from gradient to displacement by
`π * K * rho ^ 3`. -/
theorem abs_toReal_endpoint_oangle_le_of_quartic_correction
    (orbit : DFP.TwoPhaseOrbit) (C : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (rho K : ℝ) (hrho : 0 < rho)
    (hgradient : rho ≤ ‖orbit.endpointGradient k‖)
    (hradial : rho ≤ ‖orbit.endpoint k - C‖)
    (hcorrection : ‖orbit.endpointCorrection C k‖ ≤ K * rho ^ 4) :
    |(EuclideanPlane.orientation.oangle (orbit.endpointGradient k)
        (orbit.endpoint k - C)).toReal| ≤ Real.pi * K * rho ^ 3 := by
  apply Orientation.abs_toReal_oangle_le_of_cubic_perturbation
    EuclideanPlane.orientation (orbit.endpointGradient k)
      (orbit.endpoint k - C) rho K hrho hgradient hradial
  calc
    ‖(orbit.endpoint k - C) - orbit.endpointGradient k‖ =
        ‖orbit.endpointCorrection C k‖ :=
      norm_endpoint_sub_center_sub_gradient orbit C k
    _ ≤ K * rho ^ 4 := hcorrection

end DFP.TwoPhaseOrbit
