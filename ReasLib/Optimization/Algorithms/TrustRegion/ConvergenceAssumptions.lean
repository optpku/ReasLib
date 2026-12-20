/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Assumptions for Powell–Yuan trust-region convergence

A bounded, closed, convex region contains both the iterates and the trial
points from index one onward. The constraint Jacobian has full column rank
throughout this region. The sequence of Hessian approximations is uniformly
bounded, expressed through its finite-coordinate matrices.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

namespace TrustRegion

variable {n m : ℕ}

/-- A distinguished bounded, convex, closed set `omega` contains the iterates `x k` and trial
points `x k + d k` for every `k ≥ 1`. The Jacobian model `A y` has full column rank throughout
`omega`, and the Hessian approximations `B k` are uniformly bounded for `k ≥ 1`, expressed as
boundedness of the range of their finite-coordinate functions. -/
structure ConvergenceAssumptions
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (B : ℕ → Matrix (Fin n) (Fin n) ℝ) where
  omega : Set (EuclideanSpace ℝ (Fin n))
  omega_bounded : Bornology.IsBounded omega
  omega_convex : Convex ℝ omega
  omega_closed : IsClosed omega
  iterate_mem_omega (k : ℕ) (_ : 1 ≤ k) : x k ∈ omega
  trialPoint_mem_omega (k : ℕ) (_ : 1 ≤ k) : x k + d k ∈ omega
  jacobian_fullColumnRank (y : EuclideanSpace ℝ (Fin n)) (_ : y ∈ omega) :
    Matrix.rank (A y) = m
  matrix_bounded :
    Bornology.IsBounded
      (Set.range fun k : ℕ ↦ (fun i j ↦ B (k + 1) i j : Fin n → Fin n → ℝ))

/-- Membership of a point `y` in the assumptions `h` means `y ∈ h.omega`, where `h.omega` is
the distinguished bounded, convex, closed set. -/
@[implicit_reducible]
def ConvergenceAssumptions.membership
    {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {B : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    Membership (EuclideanSpace ℝ (Fin n)) (ConvergenceAssumptions x d A B) where
  mem h y := y ∈ h.omega

end TrustRegion
