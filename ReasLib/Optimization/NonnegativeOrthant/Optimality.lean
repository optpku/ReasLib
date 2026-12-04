/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Optimality
public import ReasLib.Optimization.NonnegativeOrthant.CriticalPoint
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import ReasLib.Analysis.Calculus.Gradient.LineDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convex optimality on the nonnegative orthant

At a critical point, the gradient has nonnegative inner product with
every feasible displacement. For a differentiable convex objective this
certifies global minimality, and strict convexity gives uniqueness. A
one-dimensional cubic provides a critical point that fails to minimize
over the orthant when convexity is absent.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators

namespace NonnegativeOrthant

variable {n : ℕ}
variable {J : EuclideanSpace ℝ (Fin n) → ℝ}
variable {fStar f₁ f₂ : EuclideanSpace ℝ (Fin n)}

/-- The gradient at a critical point on the nonnegative orthant has nonnegative
inner product with the displacement from that point to any feasible point. -/
private theorem inner_gradient_sub_nonneg_of_isCriticalPoint
    (hcrit : IsCriticalPoint J fStar)
    {f : EuclideanSpace ℝ (Fin n)}
    (hf : f ∈ dual_problem_feasible_set n) :
    0 ≤ inner ℝ (gradient J fStar) (f - fStar) := by
  have hsum_nonneg :
      0 ≤ ∑ i : Fin n, f i * gradient J fStar i := by
    -- Each coordinate contributes a product of two nonnegative terms.
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg ((mem_dual_problem_feasible_set.mp hf) i) (hcrit.gradientNonneg i)
  have hsum_complementarity :
      ∑ i : Fin n, fStar i * gradient J fStar i = 0 := by
    -- Complementarity kills the `fStar`-part of the inner product.
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact hcrit.complementarity i
  have hinner :
      inner ℝ (gradient J fStar) (f - fStar) =
        ∑ i : Fin n, f i * gradient J fStar i -
          ∑ i : Fin n, fStar i * gradient J fStar i := by
    -- Expand the Euclidean inner product into a coordinate sum.
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, sub_eq_add_neg]
    calc
      ∑ x, (f x + -fStar x) * (gradient J fStar) x
          = ∑ x, (f x * (gradient J fStar) x + -(fStar x * (gradient J fStar) x)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
      _ = ∑ x, f x * (gradient J fStar) x - ∑ x, fStar x * (gradient J fStar) x := by
            rw [Finset.sum_add_distrib]
            simp [sub_eq_add_neg]
  rw [hinner, hsum_complementarity, sub_zero]
  exact hsum_nonneg

/-- For the cubic objective `x ↦ (x 0 - 1)^3` on the one-dimensional
nonnegative orthant, the point `!₂[(1 : ℝ)]` is critical and the feasible
origin has a strictly smaller objective value. -/
theorem isCriticalPoint_cubic_and_not_isMinOn :
    IsCriticalPoint
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 3)
        !₂[(1 : ℝ)] ∧
      ¬ IsMinOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 3)
        (dual_problem_feasible_set 1)
        !₂[(1 : ℝ)] := by
  let J : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0 - 1) ^ 3
  let fStar : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hgrad_zero : gradient J fStar 0 = 0 := by
    have hJ_diff : DifferentiableAt ℝ J fStar := by
      -- The one-dimensional cubic objective is differentiable at the test point.
      have hcoord :=
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 fStar (0 : Fin 1)).differentiableAt
      exact (hcoord.sub_const 1).pow 3
    have hline :
        HasDerivAt
          (fun τ : ℝ ↦ J (fStar + τ • EuclideanSpace.single 0 (1 : ℝ)))
          (gradient J fStar 0)
          0 := by
      -- Identify the directional derivative with the unique gradient coordinate.
      simpa [gradient_apply_eq_fderiv_single] using
        DifferentiableAt.hasDerivAt_line_inner_gradient J fStar
          (EuclideanSpace.single 0 (1 : ℝ)) hJ_diff
    have hpow :
        HasDerivAt (fun τ : ℝ ↦ τ ^ 3) 0 0 := by
      simpa using hasDerivAt_pow 3 (0 : ℝ)
    have hline_eq :
        (fun τ : ℝ ↦ J (fStar + τ • EuclideanSpace.single 0 (1 : ℝ))) =
          fun τ : ℝ ↦ τ ^ 3 := by
      -- Along the unique coordinate direction through `fStar`, the slice is exactly `τ ↦ τ^3`.
      funext τ
      simp [J, fStar, EuclideanSpace.single]
    rw [hline_eq] at hline
    exact hline.unique hpow
  constructor
  · -- Verify the three coordinatewise critical-point conditions at `fStar`.
    refine ofConditions ?_ ?_ ?_
    · intro i
      fin_cases i
      simp
    · intro i
      fin_cases i
      simpa [J] using (show 0 ≤ (gradient J fStar) 0 by
        simp [hgrad_zero])
    · intro i
      fin_cases i
      simpa [J, fStar] using (show fStar 0 * gradient J fStar 0 = 0 by
        simp [fStar, hgrad_zero])
  · intro hmin
    have hzero_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ dual_problem_feasible_set 1 := by
      -- The origin is feasible and gives a strictly smaller objective value.
      simp
    have hvalue := hmin hzero_mem
    norm_num [J, fStar] at hvalue

/-- If `J` is convex on the nonnegative orthant and Fréchet differentiable at
every feasible point, then any orthant critical point is a global minimizer. -/
theorem IsCriticalPoint.isMinOn_of_convexOn
    (hcrit : IsCriticalPoint J fStar)
    (hJ_diff : ∀ x ∈ dual_problem_feasible_set n, DifferentiableAt ℝ J x)
    (hJ_convex : ConvexOn ℝ (dual_problem_feasible_set n) J) :
    IsMinOn J (dual_problem_feasible_set n) fStar := by
  -- Reduce the minimizer claim to the convex first-order criterion.
  exact (hJ_convex.isMinOn_iff_gradient_variational_inequality hcrit.mem_feasibleSet
    (hJ_diff fStar hcrit.mem_feasibleSet)).mpr
    (fun _ hf ↦ inner_gradient_sub_nonneg_of_isCriticalPoint hcrit hf)

/-- If `J` is strictly convex on the nonnegative orthant and Fréchet differentiable
at every feasible point, then any orthant critical point is a global minimizer. -/
theorem IsCriticalPoint.isMinOn_of_strictConvexOn
    (hcrit : IsCriticalPoint J fStar)
    (hJ_diff : ∀ x ∈ dual_problem_feasible_set n, DifferentiableAt ℝ J x)
    (hJ_strict : StrictConvexOn ℝ (dual_problem_feasible_set n) J) :
    IsMinOn J (dual_problem_feasible_set n) fStar :=
  hcrit.isMinOn_of_convexOn hJ_diff hJ_strict.convexOn

/-- If `J` is strictly convex on the nonnegative orthant and Fréchet differentiable
at every feasible point, then any orthant critical point `fStar` is feasible and
globally minimizes `J` on the orthant. Every feasible global minimizer equals `fStar`. -/
theorem IsCriticalPoint.isUniqueMinOn_of_strictConvexOn
    (hJ_diff : ∀ x ∈ dual_problem_feasible_set n, DifferentiableAt ℝ J x)
    (hJ_strict : StrictConvexOn ℝ (dual_problem_feasible_set n) J)
    (hcrit : IsCriticalPoint J fStar) :
    fStar ∈ dual_problem_feasible_set n ∧
      IsMinOn J (dual_problem_feasible_set n) fStar ∧
      ∀ g : EuclideanSpace ℝ (Fin n),
        g ∈ dual_problem_feasible_set n →
        IsMinOn J (dual_problem_feasible_set n) g →
        g = fStar := by
  have hfStar := hcrit.mem_feasibleSet
  have hminStar := hcrit.isMinOn_of_strictConvexOn hJ_diff hJ_strict
  exact ⟨hfStar, hminStar, fun g hg hmin ↦ hJ_strict.eq_of_isMinOn hmin hminStar hg hfStar⟩

/-- A strictly convex objective on the nonnegative orthant that is Fréchet
differentiable at every feasible point has at most one orthant critical point. -/
theorem IsCriticalPoint.eq_of_strictConvexOn
    (hcrit₁ : IsCriticalPoint J f₁)
    (hJ_diff : ∀ x ∈ dual_problem_feasible_set n, DifferentiableAt ℝ J x)
    (hJ_strict : StrictConvexOn ℝ (dual_problem_feasible_set n) J)
    (hcrit₂ : IsCriticalPoint J f₂) :
    f₁ = f₂ :=
  hJ_strict.eq_of_isMinOn
    (hcrit₁.isMinOn_of_strictConvexOn hJ_diff hJ_strict)
    (hcrit₂.isMinOn_of_strictConvexOn hJ_diff hJ_strict)
    hcrit₁.mem_feasibleSet hcrit₂.mem_feasibleSet

end NonnegativeOrthant
