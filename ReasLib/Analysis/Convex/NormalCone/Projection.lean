/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.NormalCone.InnerProduct
public import ReasLib.Analysis.InnerProductSpace.Chebyshev

/-!
# Normal cones and metric projection

For a convex set `C` in a real inner product space, `p` is a best approximation
to `x` exactly when the residual `x - p` belongs to the normal cone to `C` at `p`.
For a nonempty closed convex set in a Hilbert space, this condition characterizes
its metric projection.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

universe u

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- For a convex subset `C` of a real inner product space, `p` is a best approximation to `x`
from `C` exactly when the residual `x - p` belongs to the normal cone of `C` at `p`. -/
public theorem isBestApproximation_iff_sub_mem_normalCone {C : Set 𝓗}
    (hC_convex : Convex ℝ C) {x p : 𝓗} :
    IsBestApproximation x C p ↔ x - p ∈ Set.normalCone C p :=
  (isBestApproximation_iff_mem_and_inner_sub_right_nonpos hC_convex).trans
    Set.mem_normalCone_iff.symm

/-- For a nonempty closed convex subset `C` of a real Hilbert space, `p` is the metric projection
of `x` onto `C` exactly when the residual `x - p` belongs to the normal cone of `C` at `p`. -/
public theorem eq_projectionPoint_iff_sub_mem_normalCone [CompleteSpace 𝓗] {C : Set 𝓗}
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    {x p : 𝓗} :
    p = projectionPoint C (isChebyshev_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex) x ↔
      x - p ∈ Set.normalCone C p :=
  (eq_projectionPoint_iff_of_nonempty_isClosed_convex hC_nonempty hC_closed hC_convex).trans
    Set.mem_normalCone_iff.symm
