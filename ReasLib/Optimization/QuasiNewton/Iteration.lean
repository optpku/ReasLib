/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.QuasiNewton.JacobianUpdate
public import ReasLib.Analysis.Convergence.RRate

/-!
# Quasi-Newton trajectories

A trajectory records the iterates and their Jacobian or inverse Jacobian
approximations for solving `F x = 0` with a set-valued update rule. The module
defines tails of Jacobian trajectories and relates the two formulations by
inverting the approximations under the appropriate invertibility assumptions.
It also packages existence and linear convergence of all trajectories from a
specified initial pair.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Jacobian-side quasi-Newton iteration for `F` starts at `x0` and `B0`. Its iterates stay
in `D`, and each iterate and invertible Jacobian approximation form a pair in `domU`.
Each step subtracts the inverse approximation applied to `F` at the current iterate,
and the next approximation belongs to the set prescribed by `U`. -/
structure JacobianQuasiNewtonIteration
    (D : Set E) (F : E → E) (domU : Set (E × (E →L[ℝ] E))) (U : JacobianUpdateFunction E)
    (x0 : E) (B0 : E →L[ℝ] E) where
  x : ℕ → E
  B : ℕ → E →L[ℝ] E
  x_zero : x 0 = x0
  B_zero : B 0 = B0
  iterates_mem : ∀ k : ℕ, x k ∈ D
  in_dom : ∀ k : ℕ, (x k, B k) ∈ domU
  matrices_invertible : ∀ k : ℕ, (B k).IsInvertible
  step_eq : ∀ k : ℕ, x (k + 1) = quasiNewtonNextIterate F (x k) (B k)
  update_mem : ∀ k : ℕ, B (k + 1) ∈ U (x k) (B k)

/-- The tail starting at index `k` of a Jacobian-side quasi-Newton iteration `A`.
At index `j` its iterate and Jacobian approximation are `A.x (k + j)` and `A.B (k + j)`. -/
def JacobianQuasiNewtonIteration.tailFrom
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {x0 : E} {B0 : E →L[ℝ] E}
    (A : JacobianQuasiNewtonIteration D F domU U x0 B0) (k : ℕ) :
    JacobianQuasiNewtonIteration D F domU U (A.x k) (A.B k) where
  x j := A.x (k + j)
  B j := A.B (k + j)
  x_zero := rfl
  B_zero := rfl
  iterates_mem j := A.iterates_mem (k + j)
  in_dom j := A.in_dom (k + j)
  matrices_invertible j := A.matrices_invertible (k + j)
  step_eq j := by simpa only [Nat.add_succ] using A.step_eq (k + j)
  update_mem j := by simpa only [Nat.add_succ] using A.update_mem (k + j)

/-- For the specified initial pair `(x0, B0)`, there is a well-defined Jacobian-side
quasi-Newton iteration converging linearly to `xStar`, and every such iteration
from that pair converges linearly to `xStar`. -/
structure JacobianQuasiNewtonSmallStartConvergence
    (D : Set E) (F : E → E) (domU : Set (E × (E →L[ℝ] E))) (U : JacobianUpdateFunction E)
    (xStar x0 : E) (B0 : E →L[ℝ] E) : Prop where
  exists_iteration :
    ∃ A : JacobianQuasiNewtonIteration D F domU U x0 B0, LinearlyConvergesTo A.x xStar
  linear :
    ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0, LinearlyConvergesTo A.x xStar

/-- Existence of a linearly convergent Jacobian-side quasi-Newton iteration implies
that the trajectory type for the specified initial pair is inhabited. -/
theorem JacobianQuasiNewtonSmallStartConvergence.nonempty_iteration
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {B0 : E →L[ℝ] E}
    (h : JacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 B0) :
    Nonempty (JacobianQuasiNewtonIteration D F domU U x0 B0) := by
  rcases h.exists_iteration with ⟨A, _⟩
  exact ⟨A⟩

/-- The convergence proposition yields both an inhabitant of the trajectory type and
linear convergence to `xStar` for every trajectory from the specified initial pair. -/
theorem JacobianQuasiNewtonSmallStartConvergence.to_exists_and_forall
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {B0 : E →L[ℝ] E}
    (h : JacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 B0) :
    Nonempty (JacobianQuasiNewtonIteration D F domU U x0 B0) ∧
      ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
        LinearlyConvergesTo A.x xStar := by
  exact ⟨h.nonempty_iteration, h.linear⟩

/-- An inhabited Jacobian-side quasi-Newton trajectory type and linear convergence to
`xStar` of every trajectory from the initial pair `(x0, B0)` give the bundled convergence
proposition for that pair. -/
def JacobianQuasiNewtonSmallStartConvergence.of_nonempty_and_forall
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {B0 : E →L[ℝ] E}
    (h : Nonempty (JacobianQuasiNewtonIteration D F domU U x0 B0) ∧
      (∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0, LinearlyConvergesTo A.x xStar)) :
    JacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 B0 := by
  rcases h.1 with ⟨A⟩
  exact ⟨⟨A, h.2 A⟩, h.2⟩
