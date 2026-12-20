/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import ReasLib.Analysis.Convex.ConstrainedFunction
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Basis pursuit

The basis-pursuit problem minimizes the coordinate `ℓ¹` norm over the
affine fiber `A x = b` of a linear map. The module represents the constraint
by an extended-real objective and gives its evaluation on and off the fiber,
with value `⊤` at infeasible points.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {ι : Type u} [Fintype ι]
variable {Y : Type v} [AddCommMonoid Y] [Module ℝ Y]

/-- The basis-pursuit objective is the Euclidean `ℓ¹` norm restricted to the affine feasible
set `A x = b`, with value `⊤` outside that set. -/
def basis_pursuit_problem
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) : EuclideanSpace ℝ ι → EReal :=
  constrained_problem_objective (fun x ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal))
    (A ⁻¹' ({b} : Set Y))

/-- On the affine feasible set `A x = b`, the basis-pursuit objective agrees with the
Euclidean `ℓ¹` norm. -/
@[simp] theorem basis_pursuit_problem_of_eq
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) {x : EuclideanSpace ℝ ι} (hx : A x = b) :
    basis_pursuit_problem A b x = ((EuclideanSpace.l1Norm x : ℝ) : EReal) := by
  exact constrained_problem_objective_of_mem
    (fun x ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal))
    (by simpa [Set.mem_preimage] using hx)

/-- Outside the affine feasible set `A x = b`, the basis-pursuit objective takes the value `⊤`. -/
@[simp] theorem basis_pursuit_problem_of_ne
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) {x : EuclideanSpace ℝ ι} (hx : A x ≠ b) :
    basis_pursuit_problem A b x = ⊤ := by
  exact constrained_problem_objective_of_not_mem
    (fun x ↦ ((EuclideanSpace.l1Norm x : ℝ) : EReal))
    (by simpa [Set.mem_preimage] using hx)

open scoped Classical in
/-- The basis-pursuit objective equals the Euclidean `ℓ¹` norm at feasible points and `⊤`
at infeasible points. -/
@[simp] theorem basis_pursuit_problem_apply
    (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (b : Y) (x : EuclideanSpace ℝ ι) :
    basis_pursuit_problem A b x =
      if A x = b then ((EuclideanSpace.l1Norm x : ℝ) : EReal) else ⊤ := by
  by_cases hx : A x = b
  · rw [ite_eq_left hx]
    exact basis_pursuit_problem_of_eq A b hx
  · rw [ite_eq_right hx]
    exact basis_pursuit_problem_of_ne A b hx

end
