/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import Mathlib.Analysis.Normed.Module.Dual

@[expose] public section

open Set Filter Topology

/-- The Fréchet subdifferential of a real function, represented by continuous linear functionals.
Its local supporting inequality does not require convexity or completeness. -/
@[expose] def frechetSubdifferentialAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∀ ε > 0, ∀ᶠ y in 𝓝 x, -ε * ‖y-x‖ ≤ f y-f x-p (y-x)}
