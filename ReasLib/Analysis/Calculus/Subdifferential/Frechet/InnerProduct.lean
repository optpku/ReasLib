/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Fréchet subgradients in inner product spaces

The vector Fréchet subdifferential of a real-valued function is the
preimage of the dual-valued Fréchet subdifferential under the map that
sends a vector to its inner product functional. Membership is the
eventual lower support inequality with the linear term given by the
inner product. This construction works in any real inner product space.
-/

@[expose] public section
open Set Filter Topology InnerProductSpace

/-- The vector representation of the Fréchet subdifferential is a Riesz-map preimage.
No inverse Riesz map, and hence no completeness, is needed. -/
@[expose] def innerProductFrechetSubdifferentialAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' frechetSubdifferentialAt f x

@[simp]
theorem mem_innerProductFrechetSubdifferentialAt_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {x u : E} :
    u ∈ innerProductFrechetSubdifferentialAt f x ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, -ε * ‖y-x‖ ≤ f y-f x-inner ℝ u (y-x) := Iff.rfl
