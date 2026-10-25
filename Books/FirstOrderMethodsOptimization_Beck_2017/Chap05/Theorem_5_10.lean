module

public import ReasLib.Analysis.Calculus.Taylor

open scoped RealInnerProductSpace Gradient

universe u

/- Helper for Theorem 5.10: restricting a `C²` function to the affine segment from `x` to `y`
keeps it `C²` on `uIcc (0 : ℝ) 1`. -/
#check (segmentPullbackContDiffOn :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x y : E}
    (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U),
    ContDiffOn ℝ 2 (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1))

/- Helper for Theorem 5.10: the first derivative of the segment pullback at `0` is the gradient
pairing `inner ℝ (∇ f x) (y - x)`. -/
#check (segmentPullbackDerivWithinZero :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U),
    derivWithin (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) (Set.uIcc (0 : ℝ) 1) 0 =
      inner ℝ (∇ f x) (y - x))

/- Helper for Theorem 5.10: the affine line map has vanishing second iterated derivative. -/
#check (iteratedDerivTwoLineMap :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (t : ℝ),
    iteratedDeriv 2 (AffineMap.lineMap x y : ℝ → E) t = 0)

/- Helper for Theorem 5.10: the second derivative of the segment pullback is the Hessian
quadratic form evaluated on the direction `y - x`. -/
#check (segmentPullbackIteratedDerivTwo :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U)
    {t : ℝ} (ht : t ∈ Set.uIoo (0 : ℝ) 1),
    iteratedDeriv 2 (fun s : ℝ ↦ f (AffineMap.lineMap x y s)) t =
      bilinearIteratedFDerivTwo ℝ f (AffineMap.lineMap x y t) (y - x) (y - x))

/- Theorem 5.10: if a real-valued function is `C²` on an open set containing the segment
`segment ℝ x y`, then it admits the second-order Taylor expansion with Lagrange remainder along
that segment. -/
#check (linear_approximation_on_segment_with_lagrange_remainder :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U),
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x))

/- Theorem 5.10
Source-facing corollary for Theorem 5.10: if `f : ℝ^n → ℝ` is twice continuously
differentiable on an open set `U`
containing the ball `Metric.ball x r`, then every `y` in that ball admits a point `ξ` on the
segment from `x` to `y` such that the second-order Taylor expansion of `f` at `x` with Lagrange
remainder holds. The Hessian term is expressed by the canonical bilinear second derivative
`bilinearIteratedFDerivTwo`. -/
#check (linear_approximation_with_lagrange_remainder :
    ∀ {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {x y : (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hball : Metric.ball x r ⊆ U)
    (hy : y ∈ Metric.ball x r),
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x))
