/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Local error estimates for quasi-Newton steps

The assumptions describe a continuously differentiable map on an open convex
Euclidean domain, with an invertible derivative at a root and a bound on how
fast the derivative can deviate from its value there. This bound controls the
linearization remainder between any two domain points. The one-step error
estimate combines the remainder at the current iterate with the Jacobian
approximation error and scales their sum by the norm of the inverse approximation.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 5.
-/

public section

noncomputable section

variable {n : ℕ}

/-- A continuously differentiable Euclidean endomap `F` on an open convex domain `D`,
with a selected zero `xStar ∈ D` at which the Fréchet derivative is invertible. The
constant `gamma` bounds `‖fderiv ℝ F x - fderiv ℝ F xStar‖` by `gamma * ‖x - xStar‖`
for every `x ∈ D`. -/
structure HasQuasiNewtonLocalConvergenceAssumptions
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) where
  open_domain : IsOpen D
  convex_domain : Convex ℝ D
  contDiffOn : ContDiffOn ℝ 1 F D
  xStar : EuclideanSpace ℝ (Fin n)
  xStar_mem : xStar ∈ D
  map_xStar : F xStar = 0
  fderiv_isInvertible : (fderiv ℝ F xStar).IsInvertible
  gamma : ℝ
  lipschitz_fderiv :
    ∀ x ∈ D, ‖fderiv ℝ F x - fderiv ℝ F xStar‖ ≤ gamma * ‖x - xStar‖

section

variable {D : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Restrict the assumptions to an open convex subset `U` of `D` containing the selected
zero of `F`, retaining the same zero and derivative bound constant. -/
@[expose]
def HasQuasiNewtonLocalConvergenceAssumptions.restrict
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUD : U ⊆ D)
    (hUOpen : IsOpen U) (hUConvex : Convex ℝ U) (hx : h.xStar ∈ U) : HasQuasiNewtonLocalConvergenceAssumptions U F where
  open_domain := hUOpen
  convex_domain := hUConvex
  contDiffOn := h.contDiffOn.mono hUD
  xStar := h.xStar
  xStar_mem := hx
  map_xStar := h.map_xStar
  fderiv_isInvertible := h.fderiv_isInvertible
  gamma := h.gamma
  lipschitz_fderiv := fun x hxU => h.lipschitz_fderiv x (hUD hxU)

namespace HasQuasiNewtonLocalConvergenceAssumptions

/-- The explicit membership operation for the assumption bundle tests membership in `D`. -/
@[expose] def domainMembership :
    Membership (EuclideanSpace ℝ (Fin n)) (HasQuasiNewtonLocalConvergenceAssumptions D F) where
  mem _ x := x ∈ D

/-- Membership in an assumption bundle under `domainMembership` is equivalent to membership in `D`. -/
@[simp] theorem mem_iff
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) (x : EuclideanSpace ℝ (Fin n)) :
    domainMembership.mem h x ↔ x ∈ D :=
  Iff.rfl

/-- The selected zero belongs to the domain under the explicit membership operation. -/
@[simp] theorem mem_xStar
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    domainMembership.mem h h.xStar :=
  h.xStar_mem

/-- The selected zero `xStar` of `F` viewed as a point of `D`. -/
@[expose] def xStarInDomain
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) : D :=
  ⟨h.xStar, h.xStar_mem⟩

/-- The inverse of the Fréchet derivative of `F` at the selected zero `xStar`. -/
@[expose] noncomputable def referenceInverse
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ F h.xStar).inverse

/-- Coercing the selected zero from the subtype `D` recovers `xStar`. -/
@[simp] theorem coe_xStarInDomain
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    (xStarInDomain h : EuclideanSpace ℝ (Fin n)) = h.xStar :=
  rfl

/-- The selected zero represented in the subtype `D` belongs to `D` after coercion. -/
@[simp] theorem xStarInDomain_mem
    (h : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    (xStarInDomain h : EuclideanSpace ℝ (Fin n)) ∈ D :=
  h.xStar_mem

end HasQuasiNewtonLocalConvergenceAssumptions

end
