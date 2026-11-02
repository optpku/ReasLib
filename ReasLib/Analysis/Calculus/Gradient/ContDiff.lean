/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Continuity of gradients -/
public section
noncomputable section
open InnerProductSpace

/-- A nonzero order of continuous differentiability gives a continuous gradient at the point. -/
theorem ContDiffAt.continuousAt_gradient
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {n : WithTop ℕ∞} {f : E → 𝕜} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) : ContinuousAt (gradient f) x := by
  simpa only [gradient, Function.comp_def] using!
    (toDual 𝕜 E).symm.continuous.continuousAt.comp (hf.continuousAt_fderiv hn)
