/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential

/-!
# Uniform subgradient norm bounds

`SubgradientNormBoundOn f C` packages a positive constant that bounds the norm
of every continuous-dual subgradient of the extended-real function `f` at
every point of `C`. The accessor `SubgradientNormBoundOn.bound` returns the chosen
real constant.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A chosen positive real constant that uniformly bounds the norms of all continuous-dual
subgradients of an extended-real-valued function at points of a set. -/
structure SubgradientNormBoundOn (f : E → EReal) (C : Set E) where
  L_f : ℝ
  L_f_pos : 0 < L_f
  norm_le {x : E} {g : StrongDual ℝ E}
      (hx : x ∈ C) (hg : g ∈ strongDualSubdifferential f x) : ‖g‖ ≤ L_f

namespace SubgradientNormBoundOn

/-- The underlying bound constant `L_f` packaged in a subgradient norm bound. -/
def bound {f : E → EReal} {C : Set E} (h : SubgradientNormBoundOn f C) : ℝ := h.L_f

end SubgradientNormBoundOn

end
