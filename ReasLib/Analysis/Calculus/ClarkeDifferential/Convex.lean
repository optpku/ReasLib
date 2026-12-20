/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
public import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative.Convex
public import ReasLib.Analysis.Convex.Subdifferential.RightDirectionalDerivative

/-!
# Clarke and convex subdifferentials

For a real-valued function convex on the whole space and locally Lipschitz
at the point, the Clarke differential equals the convex subdifferential in
the continuous dual. Both membership conditions reduce to domination by
the one-sided directional derivative in every direction.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Section 14.1.
-/

public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a real-valued convex function on the whole space that is locally Lipschitz at `x`,
the Clarke differential at `x` equals the continuous-dual convex subdifferential at `x`. -/
theorem clarkeDifferential_eq_subdifferential_of_convexOn_of_locallyLipschitzAt
    (f : X → ℝ)
    (x : X)
    (h_convex : ConvexOn ℝ Set.univ f)
    (h_lipschitz : LocallyLipschitzAt f x) :
    clarkeDifferential f x = subdifferentialAt f x := by
  ext ξ
  constructor
  · intro hξ
    -- Move Clarke membership to the real support inequality and replace Clarke by the
    -- convex one-sided derivative.
    refine (mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn
      f x h_convex ξ).2 ?_
    intro d
    have hclarke :
        ξ d ≤ clarkeDirectionalDerivReal f x d :=
      (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
        (f := f) (x := x) h_lipschitz ξ).1 hξ d
    simpa [clarkeDirectionalDerivReal_eq_oneSided_of_convexOn
      f x d h_convex h_lipschitz] using hclarke
  · intro hξ
    -- Conversely, the convex support inequality already implies the Clarke support inequality once
    -- the directional values are identified.
    refine (mem_clarkeDifferential_real_iff_of_locallyLipschitzAt
      (f := f) (x := x) h_lipschitz ξ).2 ?_
    intro d
    have hsub :
        ξ d ≤ oneSidedDirectionalDeriv f x d :=
      (mem_subdifferential_iff_le_oneSidedDirectionalDeriv_of_convexOn
        f x h_convex ξ).1 hξ d
    simpa [clarkeDirectionalDerivReal_eq_oneSided_of_convexOn
      f x d h_convex h_lipschitz] using hsub
