/-
Copyright (c) 2026 the contributors to this file and Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Project credit: https://github.com/optpku/ReasBook
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousOn

/-!
# Continuity and Fréchet derivatives

A map between real normed spaces with a Fréchet derivative within a neighborhood
of a point is continuous at that point in the ambient space. The within-set
derivative gives continuity along the set, and the neighborhood hypothesis
upgrades it to ordinary continuity. For a real-valued function on the real line,
continuity of the scalar derivative also gives continuity of the Fréchet derivative.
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

/-- A function `f : ℝ → ℝ` with continuous scalar derivative has continuous Fréchet derivative. -/
theorem continuous_fderiv_of_continuous_deriv (f : ℝ → ℝ)
    (h_deriv : Continuous (fun x => deriv f x)) :
    Continuous (fun x => fderiv ℝ f x) := by
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingletonLIE_apply,
    toSpanSingleton_deriv] using
    (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp h_deriv
