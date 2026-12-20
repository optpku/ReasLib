/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import ReasLib.Analysis.Calculus.Gradient.LocalExtr
public import ReasLib.Optimization.Duality.FeasibleSet
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# First-order conditions on the nonnegative orthant

At a feasible local minimizer of a continuously differentiable objective, every
coordinate of the gradient is nonnegative. Each gradient coordinate also has
zero product with the corresponding coordinate of the minimizer. Thus the
gradient vanishes in coordinates where the minimizer is strictly positive.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

namespace NonnegativeOrthant

variable {n : ℕ}
variable {J : EuclideanSpace ℝ (Fin n) → ℝ}
variable {fStar : EuclideanSpace ℝ (Fin n)}

private theorem convex_feasible_set : Convex ℝ (dual_problem_feasible_set n) := by
  simpa only [dual_problem_feasible_set] using (EuclideanQuadrant.convex (n := n))

/-- Every coordinate of a vector in the nonnegative orthant is nonnegative. -/
theorem coordinate_nonneg
    (hfStar : fStar ∈ dual_problem_feasible_set n)
    (i : Fin n) :
    0 ≤ fStar i :=
  (mem_dual_problem_feasible_set.mp hfStar) i

/-- At a feasible local minimizer `fStar` of a continuously differentiable objective `J`
on the nonnegative orthant, every coordinate of `gradient J fStar` is nonnegative. -/
theorem gradient_nonneg
    (hJ : ContDiff ℝ 1 J)
    (hfStar : fStar ∈ dual_problem_feasible_set n)
    (hmin : IsLocalMinOn J (dual_problem_feasible_set n) fStar)
    (i : Fin n) :
    0 ≤ gradient J fStar i := by
  have hstep_mem : fStar + EuclideanSpace.single i (1 : ℝ) ∈ dual_problem_feasible_set n := by
    rw [mem_dual_problem_feasible_set]
    intro j
    rw [PiLp.add_apply, PiLp.single_apply]
    exact add_nonneg (coordinate_nonneg hfStar j) (by split <;> simp)
  have hnonneg :=
    IsLocalMinOn.inner_gradient_sub_nonneg J convex_feasible_set hfStar hmin
      (hJ.contDiffAt.differentiableAt one_ne_zero) hstep_mem
  simpa only [add_sub_cancel_left, EuclideanSpace.inner_single_right, RCLike.conj_to_real,
    one_mul] using hnonneg

/-- At a feasible local minimizer `fStar` of a continuously differentiable objective `J`
on the nonnegative orthant, each coordinate of `fStar` times the corresponding coordinate
of `gradient J fStar` is zero. -/
theorem complementarity
    (hJ : ContDiff ℝ 1 J)
    (hfStar : fStar ∈ dual_problem_feasible_set n)
    (hmin : IsLocalMinOn J (dual_problem_feasible_set n) fStar)
    (i : Fin n) :
    fStar i * gradient J fStar i = 0 := by
  have hzero_mem : fStar - EuclideanSpace.single i (fStar i) ∈ dual_problem_feasible_set n := by
    rw [mem_dual_problem_feasible_set]
    intro j
    rw [PiLp.sub_apply, PiLp.single_apply]
    by_cases hji : j = i
    · subst j
      simp
    · simpa only [ite_eq_right hji, sub_zero] using coordinate_nonneg hfStar j
  have hneg :=
    IsLocalMinOn.inner_gradient_sub_nonneg J convex_feasible_set hfStar hmin
      (hJ.contDiffAt.differentiableAt one_ne_zero) hzero_mem
  rw [sub_eq_add_neg fStar _, add_sub_cancel_left, inner_neg_right,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hneg
  exact le_antisymm (neg_nonneg.mp hneg)
    (mul_nonneg (coordinate_nonneg hfStar i) (gradient_nonneg hJ hfStar hmin i))

end NonnegativeOrthant
