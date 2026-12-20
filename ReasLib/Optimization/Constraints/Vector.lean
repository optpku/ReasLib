/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Constraint vectors for dual methods

A finite family of scalar constraints defines a map into the Euclidean multiplier
space by taking the constraint values as coordinates. The coordinate evaluation
rules apply in particular to the constraint vector used by the projected
dual subgradient method.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

open WithLp (toLp)

universe u

section

variable {E : Type u} {m : ℕ}

/-- The finite family of real-valued constraints `g i x` assembled into a Euclidean-valued map. -/
def dual_constraint_vector (g : Fin m → E → ℝ) : E → EuclideanSpace ℝ (Fin m) :=
  fun x ↦ toLp 2 (fun i ↦ g i x)

/-- Evaluating `dual_constraint_vector g x` at coordinate `i` returns `g i x`. -/
@[simp] theorem dual_constraint_vector_apply
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_constraint_vector g x i = g i x := by
  simp [dual_constraint_vector]

/-- The constraint vector `g(x)` in the Euclidean multiplier space `ℝ^m`. -/
abbrev dual_projected_subgradient_constraint_vector
    (g : Fin m → E → ℝ) (x : E) : EuclideanSpace ℝ (Fin m) :=
  dual_constraint_vector g x

/-- Evaluating the Euclidean constraint vector at `i` returns the constraint value `g i x`. -/
@[simp] theorem dual_projected_subgradient_constraint_vector_apply
    (g : Fin m → E → ℝ) (x : E) (i : Fin m) :
    dual_projected_subgradient_constraint_vector g x i = g i x :=
  dual_constraint_vector_apply g x i

end

end
