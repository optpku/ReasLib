/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Positivity
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subgradients of the half-square transform

For the transformed objective `f̂ = f² / 2`, a subgradient `g` at a
point `x` with `f x ≥ 0` gives the transformed subgradient `f x • g`.
Under the strict positivity condition on a set, the affine lower support
for `f̂` can be strengthened by adding half the square of the original
support slope `⟪g, y - x⟫` for points in that set.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 7.
-/

@[expose] public section

noncomputable section

universe u

variable {X : Type u}

/-- The transformed objective associated to `f` is `x ↦ (1 / 2) * f(x)^2`. -/
def relativeScaleTransformedObjective (f : X → ℝ) : X → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * (f x) ^ 2

/- Notation for the transformed objective `f̂`. -/
scoped[RelativeScaleTransformNotation] postfix:max "̂" => relativeScaleTransformedObjective

open scoped RelativeScaleTransformNotation

/-- Evaluating the transformed objective notation `f̂` recovers the formula `(1 / 2) * f(x)^2`. -/
theorem relativeScaleTransformedObjective_apply (f : X → ℝ) (x : X) :
    f̂ x = (1 / 2 : ℝ) * (f x) ^ 2 :=
  rfl

section Smul

variable {V : Type u} [SMul ℝ V]

/-- The relative-scale transform of a vector `g` at `x` scales it by the objective value `f x`. -/
def relativeScaleTransformedSubgradient (f : V → ℝ) (x g : V) : V :=
  f x • g

/- Notation for the transformed subgradient `ĝ[f; x] g`. -/
scoped[RelativeScaleTransformNotation] notation:max "ĝ[" f:arg "; " x:arg "]" =>
  relativeScaleTransformedSubgradient f x

/-- Evaluating the transformed subgradient notation gives the scaled vector `f(x) • g`. -/
theorem relativeScaleTransformedSubgradient_def (f : V → ℝ) (x g : V) :
    ĝ[f; x] g = f x • g :=
  rfl

end Smul

section InnerProduct

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `g` is a whole-space subgradient of the real-valued function `f` at `x`
and `f x` is nonnegative, then `f x • g` is a subgradient at `x` of the
half-square objective `y ↦ (1 / 2) * (f y)^2`. -/
theorem IsSubgradientAt.halfSquare
    {f : V → ℝ} {x g : V}
    (hg : IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x g) (hx_nonneg : 0 ≤ f x) :
    IsSubgradientAt (fun y ↦ (f̂ y : WithTop ℝ)) x (ĝ[f; x] g) := by
  rw [IsSubgradientAt.coe_real_iff] at hg ⊢
  intro y
  have hgap : 0 ≤ f y - f x - inner ℝ g (y - x) := by
    linarith [hg y]
  have hscaled : 0 ≤ f x * (f y - f x - inner ℝ g (y - x)) :=
    mul_nonneg hx_nonneg hgap
  have hsquare : 0 ≤ (1 / 2 : ℝ) * (f y - f x) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg (f y - f x))
  rw [relativeScaleTransformedObjective_apply, relativeScaleTransformedObjective_apply,
    relativeScaleTransformedSubgradient_def, real_inner_smul_left]
  nlinarith [hscaled, hsquare]

/-- If `f` is strictly positive on `Q`, its half-square transform satisfies a nonlinear
lower-support bound for every `x, y ∈ Q` and every whole-space subgradient `g` at `x`.
The bound adds the inner product with the scaled vector `f x • g` and half the square
of the original support slope to the transformed value at `x`. -/
theorem StrictlyPositiveOn.relativeScale_lower_support
    {Q : Set V} {f : V → ℝ}
    (hstrict : StrictlyPositiveOn Q f)
    {x y g : V} (hx : x ∈ Q) (hy : y ∈ Q)
    (hg : g ∈ subdifferentialWithin Set.univ f x) :
    f̂ y ≥
      f̂ x + inner ℝ (ĝ[f; x] g) (y - x) +
        (1 / 2 : ℝ) * (inner ℝ g (y - x)) ^ 2 := by
  let a : ℝ := f x + inner ℝ g (y - x)
  have hsupport : a ≤ f y :=
    (mem_subdifferentialWithin_iff.mp hg).2 (Set.mem_univ y)
  have hneg_support : -f y ≤ a := by
    have hpositive := hstrict.inequality hx hy hg
    dsimp [a]
    linarith
  have hsq : a ^ 2 ≤ (f y) ^ 2 := sq_le_sq' hneg_support hsupport
  have hrhs :
      f̂ x + inner ℝ (ĝ[f; x] g) (y - x) + (1 / 2 : ℝ) * (inner ℝ g (y - x)) ^ 2 =
        (1 / 2 : ℝ) * a ^ 2 := by
    rw [relativeScaleTransformedObjective_apply, relativeScaleTransformedSubgradient_def,
      real_inner_smul_left]
    dsimp [a]
    ring
  calc
    f̂ y = (1 / 2 : ℝ) * (f y) ^ 2 := relativeScaleTransformedObjective_apply f y
    _ ≥ (1 / 2 : ℝ) * a ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = f̂ x + inner ℝ (ĝ[f; x] g) (y - x) + (1 / 2 : ℝ) * (inner ℝ g (y - x)) ^ 2 :=
      hrhs.symm

end InnerProduct

end
