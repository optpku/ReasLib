/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Tactic.Ring

/-!
# Convex combinations of sampled affine minorants

At a sample point `yᵢ`, a subgradient `gᵢ` yields the affine minorant
`x ↦ f (yᵢ) + ⟪gᵢ, x - yᵢ⟫`. Evaluation of a finite weighted sum of these
affine maps is the weighted sum of the individual evaluations. With
nonnegative weights summing to one, the sum is again a global minorant
of the function.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

/-!
# Affine models at a sample point

A sample point `y`, a value `fy`, and a slope vector `g` determine the
affine map `x ↦ fy + ⟪g, x - y⟫`. If the value is sampled from a convex
function and the slope is a subgradient at the sample point, this map
is a global lower bound on the function over its convex domain.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
-/

@[expose] public section

noncomputable section

universe uE uι

open scoped BigOperators WithTopConvexAnalysis

variable {ι : Type uι}
variable {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine map with value `fy` at the sample point `y` and slope `g`. If `fy = f y` and
`g` is a subgradient there, this map supports `f` from below. -/
def sampledAffineMinorant (y g : E) (fy : ℝ) : E →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ E (fy - inner ℝ g y) +
    LinearMap.toAffineMap (((innerSL ℝ) g).toLinearMap)

/-- At `x`, the affine map sampled at `y` evaluates to `fy + ⟪g, x - y⟫`. -/
@[simp] theorem sampledAffineMinorant_apply (y g x : E) (fy : ℝ) :
    sampledAffineMinorant y g fy x = fy + inner ℝ g (x - y) := by
  simp [sampledAffineMinorant, sub_eq_add_neg, inner_add_right, inner_neg_right]
  ring

/-- Evaluating a weighted sum of sampled affine minorants at `x` gives the weighted sum of
their pointwise values `f (y i) + ⟪g i, x - y i⟫`. -/
@[simp] theorem sum_smul_sampledAffineMinorant_apply [Fintype ι]
    (α : ι → ℝ) (y g : ι → E) (f : E → ℝ) (x : E) :
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x =
      ∑ i, α i * (f (y i) + inner ℝ (g i) (x - y i)) := by
  classical
  let s : Finset ι := Finset.univ
  change (s.sum fun i ↦ α i • sampledAffineMinorant (y i) (g i) (f (y i))) x =
    s.sum fun i ↦ α i * (f (y i) + inner ℝ (g i) (x - y i))
  clear_value s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s his ih =>
      simp [his, ih, sampledAffineMinorant_apply]

/-- A weighted sum of sampled subgradient affine minorants lies below the real-valued
function `f` when all weights are nonnegative and their sum is one. -/
theorem sum_smul_sampledAffineMinorant_le
    [Fintype ι] {f : E → ℝ} (y g : ι → E)
    (hsubgrad : ∀ i, g i ∈ ∂ (fun z ↦ (f z : WithTop ℝ))((y i)))
    (α : ι → ℝ) (hα_nonneg : ∀ i, 0 ≤ α i)
    (hα_sum : ∑ i, α i = 1) (x : E) :
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x ≤ f x := by
  have hsupport : ∀ i, f (y i) + inner ℝ (g i) (x - y i) ≤ f x := by
    intro i
    exact (mem_subdifferential_coe_real_iff.mp (hsubgrad i)) x
  calc
    (∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ) x
        = ∑ i, α i * (f (y i) + inner ℝ (g i) (x - y i)) := by
          rw [sum_smul_sampledAffineMinorant_apply]
    _ ≤ ∑ i, α i * f x := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hsupport i) (hα_nonneg i)
    _ = (∑ i, α i) * f x := by
      rw [Finset.sum_mul]
    _ = f x := by
      rw [hα_sum, one_mul]

