/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Lipschitz
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Local bounds for convex functions with values in `WithTop ℝ`

Suppose the finite part of a function on Euclidean space is convex on its
effective domain. Each interior point has an open coordinate ℓ₁ ball
contained in the effective domain on which the change in value from the
center is bounded by a constant times the ℓ₁ distance to the center.
Consequently the finite part has bounded image on such a ball.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization* (2004), Chapter 3.
-/

open scoped WithTopConvexAnalysis

namespace ConvexOn

variable {n : ℕ}

/-- Each open coordinate `ℓ₁` ball is contained in the Euclidean metric ball with the same
center and radius. -/
private theorem l1_ball_subset_metric_ball
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    (EuclideanSpace.l1Seminorm n).ball x₀ r ⊆ Metric.ball x₀ r := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  exact (EuclideanSpace.norm_le_l1Seminorm (y - x₀)).trans_lt ((Seminorm.mem_ball _).1 hy)

/-- If the finite real part of a `WithTop ℝ`-valued function on `ℝⁿ` is convex on its
effective domain, every interior point `x₀` admits a positive-radius open coordinate `ℓ₁`
ball contained in that domain. On this ball the absolute change from the value at `x₀`
is bounded by a positive constant times the coordinate `ℓ₁` distance to `x₀`. -/
public theorem exists_l1_ball_abs_sub_le
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ interior (dom f)) :
    ∃ ε > 0, ∃ L > 0,
      (EuclideanSpace.l1Seminorm n).ball x₀ ε ⊆ dom f ∧
        ∀ ⦃y : EuclideanSpace ℝ (Fin n)⦄, y ∈ (EuclideanSpace.l1Seminorm n).ball x₀ ε →
          |withTopRealPart f y - withTopRealPart f x₀| ≤
            L * EuclideanSpace.l1Seminorm n (y - x₀) := by
  obtain ⟨ε, hε, hmetric, K, hK⟩ := hf.exists_lipschitzOnWith_ball hx₀
  refine ⟨ε, hε, (K : ℝ) + 1, add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one,
    l1_ball_subset_metric_ball.trans hmetric, ?_⟩
  intro y hy
  have hdist :=
    hK.dist_le_mul y (l1_ball_subset_metric_ball hy) x₀ (Metric.mem_ball_self hε)
  rw [Real.dist_eq, dist_eq_norm] at hdist
  calc
    |withTopRealPart f y - withTopRealPart f x₀| ≤ (K : ℝ) * ‖y - x₀‖ := hdist
    _ ≤ (K : ℝ) * EuclideanSpace.l1Seminorm n (y - x₀) :=
      mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Seminorm (y - x₀)) K.coe_nonneg
    _ ≤ ((K : ℝ) + 1) * EuclideanSpace.l1Seminorm n (y - x₀) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (apply_nonneg _ _)

/-- If the finite real part of a `WithTop ℝ`-valued function on `ℝⁿ` is convex on its effective
domain, each interior point admits a positive-radius open coordinate `ℓ₁` ball contained in
that domain on which the finite real part has bounded image in `ℝ`. -/
public theorem exists_l1_ball_isBounded_image
    {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ}
    (hf : ConvexOn ℝ (dom f) (withTopRealPart f))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ interior (dom f)) :
    ∃ ε > 0,
      (EuclideanSpace.l1Seminorm n).ball x₀ ε ⊆ dom f ∧
        Bornology.IsBounded
          (withTopRealPart f '' (EuclideanSpace.l1Seminorm n).ball x₀ ε) := by
  obtain ⟨ε, hε, L, hL, hsubset, hbound⟩ :=
    exists_l1_ball_abs_sub_le hf hx₀
  refine ⟨ε, hε, hsubset, ?_⟩
  have hclosed : Bornology.IsBounded (Metric.closedBall (withTopRealPart f x₀) (L * ε)) :=
    Metric.isBounded_closedBall
  refine hclosed.subset ?_
  rintro z ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq]
  exact le_trans (hbound hy) (mul_le_mul_of_nonneg_left ((Seminorm.mem_ball _).1 hy).le hL.le)

end ConvexOn
