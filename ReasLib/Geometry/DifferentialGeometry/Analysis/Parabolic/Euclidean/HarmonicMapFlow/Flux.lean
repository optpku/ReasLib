/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {X V G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Principal flux shared by both fixed-point formulations of the harmonic map flow. -/
def harmonicMapFlowFlux (A : ℝ × V → G →L[ℝ] F) (grad : X → ℝ × V → G)
    (u : X) (z : ℝ × V) : F :=
  A z (grad u z)

/-- Its difference depends linearly on the difference of the two gradients. -/
theorem harmonicMapFlowFlux_sub (A : ℝ × V → G →L[ℝ] F) (grad : X → ℝ × V → G)
    (u v : X) :
    (fun z ↦ harmonicMapFlowFlux A grad u z - harmonicMapFlowFlux A grad v z) =
      (fun z ↦ A z (grad u z - grad v z)) :=
  funext fun z => (map_sub (A z) (grad u z) (grad v z)).symm

end DifferentialGeometry.Analysis.Parabolic.Euclidean
