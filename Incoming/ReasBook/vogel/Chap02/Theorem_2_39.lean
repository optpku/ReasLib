/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Convex.Deriv
public import ReasLib.Analysis.Convex.GradientMonotonicity

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- Helper for thm_2_39: subtracting two points on the same segment scales the endpoint
difference by the parameter difference. -/
#check (_root_.AffineMap.lineMap_sub_lineMap : ∀ (x y : H) (s t : ℝ),
    AffineMap.lineMap x y s - AffineMap.lineMap x y t = (s - t) • (y - x))

/- Helper for thm_2_39: the derivative of the restriction of `J` to the segment from `x` to `y`
is the gradient paired with the segment direction `y - x`. -/
#check (_root_.deriv_lineMap_eq_inner_gradient : ∀ (J : H → ℝ) (x y : H) (t : ℝ)
    (hJ : DifferentiableAt ℝ J (AffineMap.lineMap x y t)),
    deriv (fun s : ℝ ↦ J (AffineMap.lineMap x y s)) t =
      inner ℝ (gradient J (AffineMap.lineMap x y t)) (y - x))

/- Helper for thm_2_39: gradient monotonicity on `C` makes every segment restriction of `J`
have monotone derivative on `Ioo (0 : ℝ) 1`. -/
#check (_root_.monotoneOn_deriv_lineMap_of_gradientMonotoneOn :
    ∀ (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
      (hmono : GradientMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C),
      MonotoneOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1))

/- Helper for thm_2_39: strict gradient monotonicity on `C` makes every nontrivial segment
restriction of `J` have strictly monotone derivative on `Ioo (0 : ℝ) 1`. -/
#check (_root_.strictMonoOn_deriv_lineMap_of_gradientStrictMonotoneOn :
    ∀ (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x)
      (hmono : GradientStrictMonotoneOn J C) {x y : H} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y),
      StrictMonoOn (deriv (fun t : ℝ ↦ J (AffineMap.lineMap x y t))) (Set.Ioo (0 : ℝ) 1))

/- Convexity clause of Theorem 2.39. Suppose `J` is Fréchet differentiable on a convex set `C`.
Then `J` is convex on `C` if and only if
`0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)` whenever `f1, f2 ∈ C`. -/
#check (_root_.convexOn_iff_inner_gradient_sub_nonneg : ∀ (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x),
    ConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
        0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2))

/- Reusable `GradientMonotoneOn` form of the convexity clause in Theorem 2.39,
expressed using the predicate
`GradientMonotoneOn J C`. -/
#check (_root_.convexOn_iff_gradientMonotoneOn : ∀ (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x),
    ConvexOn ℝ C J ↔ GradientMonotoneOn J C)

/- Strict-convexity clause of Theorem 2.39. Suppose `J` is Fréchet differentiable
on a convex set `C`.
Then `J` is strictly convex on `C` if and only if
`0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)` whenever
`f1, f2 ∈ C` and `f1 ≠ f2`. -/
#check (_root_.strictConvexOn_iff_inner_gradient_sub_pos : ∀ (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x),
    StrictConvexOn ℝ C J ↔
      ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
        0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2))

/- Reusable `GradientStrictMonotoneOn` form of the strict-convexity clause in Theorem 2.39,
expressed using the predicate
`GradientStrictMonotoneOn J C`. -/
#check (_root_.strictConvexOn_iff_gradientStrictMonotoneOn : ∀ (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x),
    StrictConvexOn ℝ C J ↔ GradientStrictMonotoneOn J C)

/- vogel | Chap02.Theorem_2_39 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_39
Theorem 2.39. The label `thm_2_39` records that if `J` is Fréchet differentiable on a convex
set `C`. Then `J` is convex on `C` if and only if
`0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)` whenever `f1, f2 ∈ C`.
Also, `J` is strictly convex on `C` if and only if the same inequality is
strict whenever `f1 ≠ f2`. -/
#check (_root_.convexAndStrictConvexOn_iff_gradientMonotonicityOn :
    ∀ (J : H → ℝ) {C : Set H} (hC : Convex ℝ C) (hJ : ∀ x ∈ C, DifferentiableAt ℝ J x),
      (ConvexOn ℝ C J ↔
        ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C →
          0 ≤ inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)) ∧
        (StrictConvexOn ℝ C J ↔
          ∀ ⦃f1 f2 : H⦄, f1 ∈ C → f2 ∈ C → f1 ≠ f2 →
            0 < inner ℝ (gradient J f1 - gradient J f2) (f1 - f2)))
