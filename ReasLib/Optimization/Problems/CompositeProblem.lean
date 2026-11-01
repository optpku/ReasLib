/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Bounded
public import ReasLib.Analysis.Optimization.CompositeProblem

@[expose] public section

section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- The core composite-convex minimization assumptions for `min_x (f x + g x)`: `f` and `g` are
proper, closed, and convex, `dom(g) ⊆ interior(dom(f))`, and `XStar = X^*` is the nonempty
optimal set with optimal value `FOpt = F_opt`. -/
end
