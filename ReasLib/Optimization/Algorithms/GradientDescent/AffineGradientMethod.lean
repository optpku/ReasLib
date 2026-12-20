/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Logic.Function.Iterate

/-!
# Gradient iteration for an affine field

For a linear map `A` and an offset `b` on a real module, the method subtracts
a fixed positive multiple of `A x + b` at each step. The update is an affine
self-map, and its repeated composition gives the trajectory from any initial point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The affine self-map of a real module sending `x` to `x - Lf2⁻¹ • (A x + b)`
for a positive real parameter `Lf2`. -/
def affine_gradient_step
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E - ((Lf2 : ℝ)⁻¹) • A.toAffineMap +
    AffineMap.const ℝ E (-(((Lf2 : ℝ)⁻¹) • b))

/-- Evaluating the affine-gradient step at `x` subtracts the inverse parameter times `A x + b`.
-/
@[simp] theorem affine_gradient_step_apply
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x : E) :
    affine_gradient_step A b Lf2 x =
      x - ((Lf2 : ℝ)⁻¹) • (A x + b) := by
  simp [affine_gradient_step, sub_eq_add_neg, smul_add, add_assoc, add_left_comm, add_comm]

/-- The affine-gradient trajectory starts at `x0` and recursively applies the affine step
with linear part `A`, offset `b`, and positive parameter `Lf2`. -/
def affine_gradient_method
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k)

/-- The affine-gradient trajectory equals the autonomous iteration of its affine step. -/
theorem affine_gradient_method_def
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x0 : E) :
    affine_gradient_method A b Lf2 x0 =
      fun k ↦ Nat.iterate (affine_gradient_step A b Lf2) k x0 := by
  funext k
  induction k with
  | zero => rfl
  | succ k hk =>
      simp [affine_gradient_method, hk, Function.iterate_succ_apply']

/-- The affine-gradient trajectory starts at the prescribed initial point. -/
@[simp] theorem affine_gradient_method_zero
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x0 : E) :
    affine_gradient_method A b Lf2 x0 0 = x0 :=
  rfl

/-- Each successor of the affine-gradient trajectory applies the affine step to the current
iterate. -/
@[simp] theorem affine_gradient_method_succ
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k) :=
  rfl

/-- The affine-gradient update subtracts the inverse parameter times the affine expression
evaluated at the current iterate. -/
theorem affine_gradient_method_update
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : Set.Ioi (0 : ℝ)) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_method A b Lf2 x0 k -
        ((Lf2 : ℝ)⁻¹) • (A (affine_gradient_method A b Lf2 x0 k) + b) := by
  rw [affine_gradient_method_succ, affine_gradient_step_apply]

end
