/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import ReasLib.Optimization.Constraints.Polyhedron
public import ReasLib.Optimization.LineSearch.FeasibleStep

/-!
# Choosing feasible descent directions in a polyhedron

For the constraints `Aᵀ x ≥ b`, the primal objective pairs the search
direction with the gradient on the normalized feasible-direction set.
Any such direction with a strictly negative pairing gives feasible
descent. The dual objective is the negative Euclidean norm of
`∇ f(x) - A λ`, with nonnegative multipliers on active constraints
and zero multipliers on inactive constraints.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 11.
-/

@[expose] public section

noncomputable section

namespace PolyhedralDirection

variable {n m : ℕ}

/-- The linear objective `d ↦ dᵀ ∇ f(x)` used to choose a feasible descent direction at `x`. -/
def objective
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun d ↦ inner ℝ d (gradient f x)

/-- Evaluating `objective f x` gives the directional pairing
with `gradient f x`. -/
@[simp] theorem objective_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    objective f x d = inner ℝ d (gradient f x) :=
  rfl

/-- The directional pairing with the gradient is convex on the normalized feasible-direction
set at any base point. The pairing is linear in the direction. -/
theorem convexOn_objective
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ (feasibleSet A b x) (objective f x) := by
  refine ⟨convex_feasibleSet A b x, ?_⟩
  intro d _hd e _he a c ha hc hac
  -- The objective is linear in the search direction, so Jensen holds with equality.
  have hlinear :
      objective f x (a • d + c • e) =
        a * objective f x d +
          c * objective f x e := by
    simp [objective]
  have hsmul :
      a • objective f x d +
          c • objective f x e =
        a * objective f x d +
          c * objective f x e := by
    simp [smul_eq_mul]
  rw [hsmul]
  exact hlinear.le

/-- At a feasible point of `Aᵀ x ≥ b`, a normalized feasible direction with strictly negative
gradient pairing is a feasible gradient descent direction. Strict negativity of the pairing
also forces differentiability at the base point, where the gradient would otherwise be zero. -/
theorem isFeasibleGradientDescent_of_objective_neg
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ linearlyConstrainedPolyhedron A b)
    (hd : d ∈ feasibleSet A b x)
    (hobj : objective f x d < 0) :
    LineSearch.IsFeasibleGradientDescent f x (linearlyConstrainedPolyhedron A b) d := by
  have hdescent : IsDescentDirectionAt f x d := by
    change inner ℝ (gradient f x) d < 0
    rw [real_inner_comm d (gradient f x)]
    exact hobj
  have hfeasible : IsFeasibleDirectionAt (linearlyConstrainedPolyhedron A b) x d := by
    rw [isFeasibleDirectionAt_iff]
    refine ⟨hdescent.direction_ne, ?_⟩
    -- The linearly constrained search conditions give a uniform feasible segment in the polyhedron.
    exact exists_smallStep A b hx hd
  exact
    (LineSearch.isFeasibleGradientDescent_iff_feasible_and_descent
      f x d (linearlyConstrainedPolyhedron A b)).2 ⟨hfeasible, hdescent⟩

/-- The dual feasible multipliers are nonnegative on the active constraints of `Aᵀ x ≥ b`
and vanish on the inactive constraints. -/
def dualFeasibleSet
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam |
    (∀ i ∈ activeConstraints A b x, 0 ≤ lam i) ∧
      ∀ i ∉ activeConstraints A b x, lam i = 0}

/-- Membership in `dualFeasibleSet A b x` is exactly the
nonnegativity condition on active multipliers together with vanishing off the active set. -/
@[simp] theorem mem_dualFeasibleSet_iff
    (A : Matrix (Fin n) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    lam ∈ dualFeasibleSet A b x ↔
      (∀ i ∈ activeConstraints A b x, 0 ≤ lam i) ∧
        ∀ i ∉ activeConstraints A b x, lam i = 0 :=
  Iff.rfl

/-- The dual objective of the normalized feasible-direction search is
`λ ↦ -‖∇ f(x) - A λ‖`, using the Euclidean norm. -/
def dualObjective
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) → ℝ :=
  fun lam ↦ -‖gradient f x - Matrix.toLpLin 2 2 A lam‖

/-- Evaluating `dualObjective f A x` gives the dual
objective formula `-‖∇ f(x) - A λ‖`. -/
@[simp] theorem dualObjective_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    dualObjective f A x lam =
      -‖gradient f x - WithLp.toLp 2 (A.mulVec lam.ofLp)‖ :=
  rfl

end PolyhedralDirection
