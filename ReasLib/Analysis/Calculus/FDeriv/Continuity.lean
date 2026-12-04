/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Ambient continuity from a within-set derivative

A map between real normed spaces with a Fréchet derivative within a neighborhood
of a point is continuous at that point in the ambient space. The within-set
derivative gives continuity along the set, and the neighborhood hypothesis
upgrades it to ordinary continuity.
-/

public section

open scoped Topology

universe u v

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- If `T` has Fréchet derivative `A` at `x` within a neighborhood `C` of `x`, then `T` is
continuous at `x` in the ambient space. -/
theorem HasFDerivWithinAt.continuousAt_of_mem_nhds
    {C : Set H} {T : H → K} {x : H} {A : H →L[ℝ] K}
    (hT : HasFDerivWithinAt T A C x) (hC : C ∈ 𝓝 x) :
    ContinuousAt T x := by
  -- Fréchet differentiability gives continuity within `C`, and the neighborhood hypothesis
  -- upgrades that local continuity to ordinary continuity at `x`.
  simpa using hT.continuousWithinAt.continuousAt hC
