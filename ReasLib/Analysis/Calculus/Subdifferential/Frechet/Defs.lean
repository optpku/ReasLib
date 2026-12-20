/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import Mathlib.Analysis.Normed.Module.Dual

/-!
# The Fréchet subdifferential in the continuous dual

A continuous linear functional is a Fréchet subgradient at `x` if it
supports the increment of a real-valued function from below near `x`,
up to an error bounded by `ε ‖y - x‖` for each positive `ε`. The
definition applies to arbitrary real-valued functions on real normed
spaces.
-/

@[expose] public section

open Set Filter Topology

/-- The Fréchet subdifferential of a real function, represented by continuous linear functionals.
Its local supporting inequality does not require convexity or completeness. -/
@[expose] def frechetSubdifferentialAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, -ε * ‖y-x‖ ≤ f y-f x-p (y-x)}
