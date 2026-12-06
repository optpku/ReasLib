/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.LineDeriv
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.Hessian.Operator
public import ReasLib.Analysis.Convex.Hessian
public import ReasLib.Analysis.Calculus.Gradient.Taylor

/-!
# Hessian criteria for convexity and the second-order Taylor formula

For real-valued functions on a real Hilbert space, the Hessian gives criteria for
convexity and strict convexity on open convex sets. At a point of `C²` regularity,
the gradient and Hessian give the linear and quadratic terms of the Taylor expansion.
-/

open Asymptotics
open scoped Topology

universe u

/- vogel | Chap02.Theorem_2_42 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_42

(1) A `C²` function `J` on an open convex set `C` is convex on `C` if and only if
its Hessian is positive semidefinite at every interior point of `C`.
-/
#check (_root_.convexOn_iff_hessian_isPositiveOnInterior :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C),
    ConvexOn ℝ C J ↔ ∀ f ∈ interior C, (hessian J f).IsPositive)

/- Since `C` is open, the same equivalence can be stated at every point of `C`. -/
#check (_root_.convexOn_iff_hessian_isPositive :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C),
    ConvexOn ℝ C J ↔ ∀ f ∈ C, (hessian J f).IsPositive)

/- (2) If the Hessian quadratic form of a `C²` function `J` is strictly positive
on every nonzero direction at every interior point of the open convex set `C`,
then `J` is strictly convex on `C`. -/
#check (_root_.strictConvexOn_of_hessian_inner_posOnInterior :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ interior C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v),
    StrictConvexOn ℝ C J)

/- Openness also gives the strict convexity criterion with positivity on all of `C`. -/
#check (_root_.strictConvexOn_of_hessian_inner_pos :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v),
    StrictConvexOn ℝ C J)

/- (3) At a point `f` where `J` is `C²`, the Taylor expansion uses the gradient
pairing and half the Hessian quadratic form. One remainder gives the equality
for every increment and is little-o of the squared increment norm at zero. -/
#check (_root_.secondOrderTaylorFormulaAt_of_contDiffAt :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f),
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h)

/- The derivative along the affine line from `x` to `y` is the gradient paired
with the line direction `y - x`. -/
#check (_root_.hasDerivAt_lineMap_eq_inner_gradient :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {x y : H} {t : ℝ}
    (hJt : ContDiffAt ℝ 2 J (AffineMap.lineMap x y t)),
    HasDerivAt (fun r : ℝ ↦ J (AffineMap.lineMap x y r))
      (inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x)) t)

/- The derivative of that gradient pairing along the line is the Hessian
quadratic form in the direction `y - x`. -/
#check (_root_.hasDerivAt_inner_gradient_lineMap :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {x y : H} {t : ℝ}
    (hJt : ContDiffAt ℝ 2 J (AffineMap.lineMap x y t)),
    HasDerivAt (fun r : ℝ ↦ inner ℝ (gradient J (AffineMap.lineMap x y r)) (y - x))
      (inner ℝ (hessian J (AffineMap.lineMap x y t) (y - x)) (y - x)) t)

/- Positive semidefiniteness of the Hessian on `C` implies gradient monotonicity. -/
#check (_root_.gradientMonotoneOn_of_hessian_isPositive :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, (hessian J f).IsPositive),
    GradientMonotoneOn J C)

/- Strict positivity of the Hessian quadratic form on nonzero directions
implies strict gradient monotonicity on `C`. -/
#check (_root_.gradientStrictMonotoneOn_of_hessian_inner_pos :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v),
    GradientStrictMonotoneOn J C)

/- Convexity of `J` on `C` gives a positive semidefinite Hessian at every point
of `C`. The operator positivity predicate includes self-adjointness. -/
#check (_root_.hessian_isPositive_of_convexOn :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hconv : ConvexOn ℝ C J),
    ∀ f ∈ C, (hessian J f).IsPositive)
