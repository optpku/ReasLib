/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.Calculus.Deriv.Slope


set_option autoImplicit false
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivWithinAt_left_of_mem_nhdsLE
    {f : ℝ → F} {J : Set ℝ} {t : ℝ}
    (hf : DifferentiableWithinAt ℝ f J t) (hJ : J ∈ 𝓝[≤] t) :
    HasDerivWithinAt f (derivWithin f (Iic t) t) J t := by
  have hleft : HasDerivWithinAt f (derivWithin f J t) (Iic t) t :=
    hf.hasDerivWithinAt.mono_of_mem_nhdsWithin hJ
  rw [hleft.derivWithin (uniqueDiffWithinAt_Iic t)]
  exact hf.hasDerivWithinAt

end DifferentialGeometry.Analysis
