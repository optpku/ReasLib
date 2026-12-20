/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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

/-- An inverse-Jacobian quasi-Newton iteration starts at `(x0, H0)`, keeps its iterates in `D`,
and keeps each pair `(xₖ, Hₖ)` in `domU`. The point update is
`xₖ₊₁ = xₖ - Hₖ(F xₖ)`, and the next inverse approximation lies in `U xₖ Hₖ`. -/
structure InverseJacobianQuasiNewtonIteration
    (D : Set E) (F : E → E) (domU : Set (E × (E →L[ℝ] E))) (U : JacobianUpdateFunction E)
    (x0 : E) (H0 : E →L[ℝ] E) where
  x : ℕ → E
  H : ℕ → E →L[ℝ] E
  x_zero : x 0 = x0
  H_zero : H 0 = H0
  iterates_mem : ∀ k : ℕ, x k ∈ D
  in_dom : ∀ k : ℕ, (x k, H k) ∈ domU
  step_eq : ∀ k : ℕ, x (k + 1) = inverseQuasiNewtonNextIterate F (x k) (H k)
  update_mem : ∀ k : ℕ, H (k + 1) ∈ U (x k) (H k)

namespace JacobianQuasiNewtonIteration

/-- At each stage of a Jacobian iteration over the domain and update induced by inversion,
the current point and the inverse of its Jacobian approximation form an admissible pair. -/
theorem inverse_inDom
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A :
      JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U)
        x0 B0) (k : ℕ) :
    (A.x k, (A.B k).inverse) ∈ domU := by
  have h_dom : (A.B k).IsInvertible ∧ (A.x k, (A.B k).inverse) ∈ domU := by
    simpa [jacobianDomOfInverse] using A.in_dom k
  exact h_dom.2

/-- For a Jacobian iteration over the domain and update induced by inversion, the point step
is the inverse-side step with the inverse of the current Jacobian approximation. -/
theorem inverse_step_eq
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A :
      JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U)
        x0 B0) (k : ℕ) :
    A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) ((A.B k).inverse) := by
  simpa [inverseQuasiNewtonNextIterate, quasiNewtonNextIterate] using A.step_eq k

/-- For a Jacobian iteration over the domain and update induced by inversion, the inverse of
the next Jacobian approximation belongs to the inverse-side update set prescribed by `U`. -/
theorem inverse_update_mem
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A :
      JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U)
        x0 B0) (k : ℕ) :
    (A.B (k + 1)).inverse ∈ U (A.x k) ((A.B k).inverse) := by
  have h_update :
      (A.B k).IsInvertible ∧
        (A.B (k + 1)).IsInvertible ∧
          (A.B (k + 1)).inverse ∈ U (A.x k) (A.B k).inverse := by
    simpa [jacobianUpdateOfInverse] using A.update_mem k
  exact h_update.2.2

/-- At each stage of a Jacobian iteration over the domain and update induced by inversion,
the point lies in `D` and its pair with the inverse approximation is admissible. The point
step and next inverse approximation satisfy the inverse-side step and update laws. -/
theorem inverse_stepSpec
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {B0 : E →L[ℝ] E}
    (A :
      JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U)
        x0 B0) (k : ℕ) :
    A.x k ∈ D ∧
      (A.x k, (A.B k).inverse) ∈ domU ∧
      A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) ((A.B k).inverse) ∧
      (A.B (k + 1)).inverse ∈ U (A.x k) ((A.B k).inverse) := by
  exact ⟨A.iterates_mem k, A.inverse_inDom k, A.inverse_step_eq k, A.inverse_update_mem k⟩

/-- A Jacobian iteration over the domain and update induced by inversion with initial operator
`H0.inverse` gives an inverse iteration starting at `H0`, with the same points and the
stagewise inverses of its Jacobian approximations. -/
def toInverseIteration
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E}
    (A :
      JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U)
        x0 H0.inverse) :
    InverseJacobianQuasiNewtonIteration D F domU U x0 H0 :=
  { x := A.x
    H := fun k ↦ (A.B k).inverse
    x_zero := A.x_zero
    H_zero := by
      have hH0inv : H0.inverse.IsInvertible := by
        simpa [A.B_zero] using A.matrices_invertible 0
      have hH0 : H0.IsInvertible :=
        ContinuousLinearMap.IsInvertible.of_isInvertible_inverse hH0inv
      simpa [A.B_zero] using ContinuousLinearMap.IsInvertible.inverse_inverse hH0
    iterates_mem := A.iterates_mem
    in_dom := A.inverse_inDom
    step_eq := A.inverse_step_eq
    update_mem := A.inverse_update_mem }

end JacobianQuasiNewtonIteration

namespace InverseJacobianQuasiNewtonIteration

/-- An inverse iteration with invertible approximations gives a Jacobian iteration over the
domain and update induced by inversion, with the same points and the stagewise inverses of
its inverse approximations. -/
def toJacobian
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E}
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0)
    (h_invertible : ∀ k : ℕ, (A.H k).IsInvertible) :
    JacobianQuasiNewtonIteration D F (jacobianDomOfInverse domU) (jacobianUpdateOfInverse U) x0
      H0.inverse :=
  { x := A.x
    B := fun k ↦ (A.H k).inverse
    x_zero := A.x_zero
    B_zero := by simp [A.H_zero]
    iterates_mem := A.iterates_mem
    in_dom := fun k ↦ by
      refine ⟨ContinuousLinearMap.IsInvertible.inverse (h_invertible k), ?_⟩
      simpa [ContinuousLinearMap.IsInvertible.inverse_inverse (h_invertible k)] using
        A.in_dom k
    matrices_invertible := fun k ↦
      ContinuousLinearMap.IsInvertible.inverse (h_invertible k)
    step_eq := fun k ↦ by
      exact (A.step_eq k).trans
        (inverseQuasiNewtonNextIterate_eq_quasiNewtonNextIterate_inverse F (A.x k) (A.H k)
          (h_invertible k))
    update_mem := fun k ↦ by
      refine
        ⟨ContinuousLinearMap.IsInvertible.inverse (h_invertible k),
          ContinuousLinearMap.IsInvertible.inverse (h_invertible (k + 1)), ?_⟩
      simpa [ContinuousLinearMap.IsInvertible.inverse_inverse (h_invertible k),
        ContinuousLinearMap.IsInvertible.inverse_inverse (h_invertible (k + 1))] using
        A.update_mem k }

/-- Every stage of an inverse-Jacobian quasi-Newton iteration satisfies the ambient-domain,
admissibility, step, and update-membership laws. -/
theorem stepSpec
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {x0 : E} {H0 : E →L[ℝ] E}
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0) (k : ℕ) :
    A.x k ∈ D ∧
      (A.x k, A.H k) ∈ domU ∧
      A.x (k + 1) = inverseQuasiNewtonNextIterate F (A.x k) (A.H k) ∧
      A.H (k + 1) ∈ U (A.x k) (A.H k) := by
  exact ⟨A.iterates_mem k, A.in_dom k, A.step_eq k, A.update_mem k⟩

end InverseJacobianQuasiNewtonIteration

/-- For the fixed initial point `x0` and inverse-Jacobian approximation `H0`, there exists
an inverse-Jacobian quasi-Newton iteration on the prescribed domain and update rule whose point
sequence converges linearly to `xStar`. Every such iteration from that pair converges linearly
to `xStar`. -/
structure InverseJacobianQuasiNewtonSmallStartConvergence
    (D : Set E) (F : E → E) (domU : Set (E × (E →L[ℝ] E))) (U : JacobianUpdateFunction E)
    (xStar x0 : E) (H0 : E →L[ℝ] E) : Prop where
  exists_iteration :
    ∃ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0, LinearlyConvergesTo A.x xStar
  linear :
    ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0, LinearlyConvergesTo A.x xStar

namespace InverseJacobianQuasiNewtonSmallStartConvergence

/-- For the fixed initial pair `(x0, H0)`, if every inverse-Jacobian quasi-Newton iteration
has invertible approximations at every stage, the inverse convergence proposition yields
Jacobian-side convergence on the domain and update induced by inversion, starting at
`(x0, H0.inverse)`. The trajectory conversions preserve the point sequences. -/
def toJacobian
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))} {U : JacobianUpdateFunction E}
    {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0)
    (h_invertible :
      ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0, ∀ k : ℕ,
        (A.H k).IsInvertible) :
    JacobianQuasiNewtonSmallStartConvergence D F (jacobianDomOfInverse domU)
      (jacobianUpdateOfInverse U) xStar x0 H0.inverse :=
  { exists_iteration := by
      rcases h.exists_iteration with ⟨A, hA⟩
      exact ⟨A.toJacobian (h_invertible A), hA⟩
    linear := fun A ↦ h.linear A.toInverseIteration }

/-- Existence of a linearly convergent inverse-Jacobian quasi-Newton iteration implies that
the trajectory type for the fixed initial pair `(x0, H0)` is inhabited. -/
theorem nonempty_iteration
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0) :
    Nonempty (InverseJacobianQuasiNewtonIteration D F domU U x0 H0) := by
  rcases h.exists_iteration with ⟨A, _⟩
  exact ⟨A⟩

/-- The inverse convergence proposition gives an inhabited trajectory type for the fixed
initial pair `(x0, H0)` and linear convergence to `xStar` of every trajectory from that pair. -/
theorem to_exists_and_forall
    {D : Set E} {F : E → E} {domU : Set (E × (E →L[ℝ] E))}
    {U : JacobianUpdateFunction E} {xStar x0 : E} {H0 : E →L[ℝ] E}
    (h : InverseJacobianQuasiNewtonSmallStartConvergence D F domU U xStar x0 H0) :
    Nonempty (InverseJacobianQuasiNewtonIteration D F domU U x0 H0) ∧
      ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
        LinearlyConvergesTo A.x xStar := by
  exact ⟨h.nonempty_iteration, h.linear⟩

end InverseJacobianQuasiNewtonSmallStartConvergence
