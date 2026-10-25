/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Calculus.LineMap
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

open scoped RealInnerProductSpace Gradient

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A twice continuously differentiable real-valued function on an open set containing a
segment has a linear approximation whose exact remainder is half its Hessian quadratic form
at an intermediate point of the segment. -/
theorem linear_approximation_on_segment_with_lagrange_remainder
    {U : Set E} {f : E → ℝ} {x y : E}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsegment : segment ℝ x y ⊆ U) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap x y t)
  have hφ : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
    -- Restrict `f` to the affine segment so that one-variable Taylor applies on `[0, 1]`.
    simpa [φ] using segmentPullbackContDiffOn (f := f) (x := x) (y := y) hf hsegment
  obtain ⟨θ, hθ, hTaylor⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := φ) (x := (1 : ℝ)) (x₀ := (0 : ℝ)) (n := 1) one_ne_zero.symm hφ
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) 1 := by
    simpa [Set.uIoo_of_lt zero_lt_one] using hθ
  have hTaylor' :
      φ 1 = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
    -- Normalize the one-variable Taylor polynomial of order `1` and solve for `φ 1`.
    have hTaylorNorm' :
        φ 1 - (φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0) = iteratedDeriv 2 φ θ / 2 := by
      simpa [taylorWithinEval_succ, taylor_within_zero_eval, Set.uIcc_of_lt zero_lt_one] using
        hTaylor
    calc
      φ 1 = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + iteratedDeriv 2 φ θ / 2 := by
        linarith [hTaylorNorm']
      _ = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0
            + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
        ring
  let ξ : E := AffineMap.lineMap x y θ
  have hξ_segment : ξ ∈ segment ℝ x y := by
    -- The Lagrange point on `(0, 1)` corresponds to a point on the geometric segment.
    rw [segment_eq_image_lineMap]
    refine ⟨θ, ⟨le_of_lt hθ'.1, le_of_lt hθ'.2⟩, rfl⟩
  refine ⟨ξ, hξ_segment, ?_⟩
  -- Rewrite the scalar Taylor formula back in terms of `f`, `∇ f`, and the Hessian quadratic form.
  calc
    f y = φ 1 := by
      simp [φ, AffineMap.lineMap_apply_one]
    _ = φ 0 + derivWithin φ (Set.uIcc (0 : ℝ) 1) 0 + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := hTaylor'
    _ = f x + inner ℝ (∇ f x) (y - x) + (1 / 2 : ℝ) * iteratedDeriv 2 φ θ := by
      rw [segmentPullbackDerivWithinZero (hU_open := hU_open) (hf := hf) (hsegment := hsegment)]
      simp [φ, AffineMap.lineMap_apply_zero]
    _ = f x + inner ℝ (∇ f x) (y - x)
          + (1 / 2 : ℝ)
              * bilinearIteratedFDerivTwo ℝ f
                  (AffineMap.lineMap x y θ) (y - x) (y - x) := by
      rw [segmentPullbackIteratedDerivTwo
        (hU_open := hU_open) (hf := hf) (hsegment := hsegment) (ht := hθ)]
    _ = f x + inner ℝ (∇ f x) (y - x)
          + (1 / 2 : ℝ)
              * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
      simp [ξ]

end

section

variable {n : ℕ}

/-- A twice continuously differentiable real-valued function on an open set containing a
Euclidean ball has, at every point in the ball, a linear approximation with Lagrange remainder
given by its bilinear Hessian at a point on the segment from the center. -/
theorem linear_approximation_with_lagrange_remainder
    {U : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → ℝ} {x y : (EuclideanSpace ℝ (Fin n))} {r : ℝ}
    (hU_open : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hball : Metric.ball x r ⊆ U)
    (hy : y ∈ Metric.ball x r) :
    ∃ ξ ∈ segment ℝ x y,
      f y = f x + inner ℝ (∇ f x) (y - x)
        + (1 / 2 : ℝ) * bilinearIteratedFDerivTwo ℝ f ξ (y - x) (y - x) := by
  apply linear_approximation_on_segment_with_lagrange_remainder hU_open hf
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hy)
  exact ((convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy).trans hball

end
