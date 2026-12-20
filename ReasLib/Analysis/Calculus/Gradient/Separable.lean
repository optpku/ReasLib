/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import ReasLib.Analysis.Calculus.Gradient.Euclidean
import ReasLib.Analysis.Calculus.Gradient.Add

/-!
# Derivatives of coordinatewise functions

For scalar functions applied to individual coordinates of a Euclidean vector,
the gradient of their sum consists of the scalar derivatives in the same
coordinate order. The vector-valued map that applies the same functions
coordinatewise has a diagonal Fréchet derivative with those entries.
-/

public section

open scoped BigOperators Gradient

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If each scalar function `g i` has derivative `a i` at `x i`, the sum of the functions
applied to their respective coordinates has gradient with coordinates `a i` at `x`. -/
theorem hasGradientAt_sum_comp_coordinate (g : ι → ℝ → ℝ) (a : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (h : ∀ i, HasDerivAt (g i) (a i) (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, g i (y i))
      (∑ i, single i (a i)) x := by
  refine HasGradientAt.sum (u := Finset.univ) fun i _ ↦ ?_
  rw [hasGradientAt_iff_hasFDerivAt, toDual_single_eq_smul_proj]
  exact (h i).comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) x i)

/-- Applying each scalar function `g i` to its own coordinate gives a diagonal Fréchet
derivative at `x`, with diagonal entries `a i` when `g i` has derivative `a i` at `x i`. -/
theorem hasFDerivAt_sum_single_comp_coordinate (g : ι → ℝ → ℝ) (a : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (h : ∀ i, HasDerivAt (g i) (a i) (x i)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ∑ i, single i (g i (y i)))
      (∑ i, (a i • (PiLp.proj 2 (fun _ : ι ↦ ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ)).smulRight
        (single i (1 : ℝ))) x := by
  refine HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  have hsingle :
      (fun y : EuclideanSpace ℝ ι ↦ g i (y i) • single i (1 : ℝ)) =
        (fun y : EuclideanSpace ℝ ι ↦ single i (g i (y i))) := by
    funext y
    ext j
    by_cases hj : j = i <;> simp [PiLp.smul_apply, PiLp.single_apply, hj]
  rw [← hsingle]
  exact ((h i).comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (p := 2) (𝕜 := ℝ) (E := fun _ : ι ↦ ℝ) x i)).smul_const
      (single i (1 : ℝ))

end EuclideanSpace
