/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.PathEnergy
public import ReasLib.Analysis.Convex.SeminormSmooth.Hessian

import Mathlib.Tactic.NormNum

/-!
# Smoothness from a path-energy Hessian

A `C²` function on Euclidean space whose Hessian quadratic form is `L / 4`
times a prefix path energy is convex and has an `L`-Lipschitz gradient.
The Hessian is positive semidefinite because the path energy is nonnegative,
and the upper bound of four times the squared Euclidean norm gives the
smoothness constant.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

open InnerProductSpace
open scoped Gradient

variable {n : ℕ} (L : NNReal) (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)

/-- A globally `C²` objective whose Hessian quadratic form is `L / 4` times the prefix path
energy is smooth and convex with constant `L` for the Euclidean norm seminorm. -/
theorem ConvexC1SeminormSmooth.of_path_hessian
    (hf_C2 : ContDiff ℝ 2 f)
    (hH : ∀ x h : EuclideanSpace ℝ (Fin n),
      inner ℝ (hessian f x h) h = ((L : ℝ) / 4) * nesterovChainQuadraticForm k h) :
    ConvexC1SeminormSmooth (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) L f := by
  apply (convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded
    (p := normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) hf_C2).2
  intro x h
  rw [hH x h]
  have hscale : 0 ≤ (L : ℝ) / 4 := div_nonneg L.2 (by norm_num)
  refine ⟨mul_nonneg hscale (nesterovChainQuadraticForm_nonneg k h), ?_⟩
  have hfour : (L : ℝ) / 4 * 4 = (L : ℝ) := div_mul_cancel₀ _ (by norm_num)
  calc
    (L : ℝ) / 4 * nesterovChainQuadraticForm k h
        ≤ (L : ℝ) / 4 * (4 * ‖h‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (nesterovChainQuadraticForm_le_four_mul_norm_sq k h) hscale
    _ = (L : ℝ) * (normSeminorm ℝ (EuclideanSpace ℝ (Fin n)) h) ^ 2 := by
      rw [← mul_assoc, hfour, coe_normSeminorm]

/-- A globally `C²` Euclidean objective whose Hessian quadratic form is `L / 4` times the
prefix path energy is convex on the whole space and has an `L`-Lipschitz gradient. -/
theorem convexOn_and_lipschitzWith_gradient_of_path_hessian
    (hf_C2 : ContDiff ℝ 2 f)
    (hH : ∀ x h : EuclideanSpace ℝ (Fin n),
      inner ℝ (hessian f x h) h = ((L : ℝ) / 4) * nesterovChainQuadraticForm k h) :
    ConvexOn ℝ Set.univ f ∧ LipschitzWith L (∇ f) := by
  have hf := ConvexC1SeminormSmooth.of_path_hessian L k f hf_C2 hH
  exact ⟨hf.convexOn, hf.gradient_lipschitz⟩
