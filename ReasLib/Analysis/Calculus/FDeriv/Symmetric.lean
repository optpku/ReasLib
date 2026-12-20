/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Symmetry of the second Fréchet derivative on an open neighborhood

Suppose a map between real normed spaces has a specified Fréchet derivative
throughout an open neighborhood of a point. If that derivative is itself Fréchet
differentiable at the point, the resulting continuous bilinear map is symmetric
in its two arguments.
-/

public section

open Filter
open scoped Topology

universe u v

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- If `DT` gives the Fréchet derivative of `T` throughout an open neighborhood `U` of `x`,
and `DT` has Fréchet derivative `D2T` at `x`, then the bilinear second Fréchet derivative
`(y, z) ↦ D2T y z` is symmetric. -/
theorem second_derivative_symmetric_of_isOpen
    {T : H → K} {DT : H → H →L[ℝ] K} {D2T : H →L[ℝ] H →L[ℝ] K}
    {U : Set H} {x : H}
    (hU : IsOpen U) (hx : x ∈ U)
    (hT : ∀ y ∈ U, HasFDerivAt T (DT y) y)
    (hDT : HasFDerivAt DT D2T x) :
    ∀ y z : H, D2T y z = D2T z y := by
  have hT_eventually : ∀ᶠ y in 𝓝 x, HasFDerivAt T (DT y) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hT y hy
  intro y z
  exact second_derivative_symmetric_of_eventually_of_real hT_eventually hDT y z
