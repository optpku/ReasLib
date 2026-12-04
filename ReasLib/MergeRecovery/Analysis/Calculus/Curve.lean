/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Pi
public import ReasLib.Analysis.Calculus.Curve
public import ReasLib.MergeRecovery.PrivateAccess

/-!
# Velocities of right-feasible curves

If a differentiable curve passes through a point at time zero and lies
in a feasible set for all sufficiently small positive times, its
velocity at zero belongs to the positive tangent cone of the set
at that point.
-/

@[expose] public section

section

open Set Filter Topology
/-- ReasLib/MergeRecovery/Analysis/Calculus/Curve.lean: The velocity of a right-feasible differentiable curve is a positive tangent direction. -/
theorem HasDerivAt.source0_mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} {x v : E} {γ : ℝ → E}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = x)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ F) : v ∈ posTangentConeAt F x := by
  exact hγ.mem_posTangentConeAt h0 hF

