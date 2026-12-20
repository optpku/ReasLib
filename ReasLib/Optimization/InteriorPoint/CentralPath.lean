/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Order.PositiveOrthant.Euclidean

/-!
# Central paths for residual maps

A central-path point for a residual map `F` is a state `(x, y, λ)` satisfying
`F (x, y, λ) = (0, 0, τ e)`, where `e` is the all-ones vector and both `y` and
`λ` are coordinatewise strictly positive. The central path consists of all
such states as the parameter `τ` ranges over the positive reals.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

public section

noncomputable section

namespace PrimalDual

/-- A central-path state `(x, y, λ)` has three real Euclidean blocks of dimensions
`n`, `m`, and `m`, respectively. -/
structure CentralPathState (n m : ℕ) where
  x : EuclideanSpace ℝ (Fin n)
  y : EuclideanSpace ℝ (Fin m)
  lam : EuclideanSpace ℝ (Fin m)

/-- The residual target `(0, 0, τ e)` has zero first and second blocks and third block
constant with value `τ`. -/
@[expose]
def CentralPathState.tauTarget {n m : ℕ} (τ : ℝ) : CentralPathState n m :=
  ⟨0, 0, WithLp.toLp 2 (fun _ : Fin m ↦ τ)⟩

variable {n m : ℕ}

/-- A state `(x, y, λ)` is a `τ`-central-path point for the residual map `F` when
`F (x, y, λ) = (0, 0, τ e)` and both `y` and `λ` are coordinatewise strictly positive. -/
@[expose] def IsTauCentralPathPoint
    (F : CentralPathState n m → CentralPathState n m) (τ : ℝ)
    (point : CentralPathState n m) : Prop :=
  F point = CentralPathState.tauTarget τ ∧
    EuclideanSpace.IsStrictlyPositive point.y ∧
    EuclideanSpace.IsStrictlyPositive point.lam

/-- Unfolding `IsTauCentralPathPoint F τ point` gives the residual equation `F point = (0, 0, τ e)`
and strict positivity of the `y`- and `λ`-components. -/
@[simp] theorem isTauCentralPathPoint_iff
    (F : CentralPathState n m → CentralPathState n m) (τ : ℝ)
    (point : CentralPathState n m) :
    IsTauCentralPathPoint F τ point ↔
      F point = CentralPathState.tauTarget τ ∧
        EuclideanSpace.IsStrictlyPositive point.y ∧
        EuclideanSpace.IsStrictlyPositive point.lam :=
  Iff.rfl

/-- The central path `𝒞` attached to the residual map `F` is
the set of triples `(x_τ, y_τ, λ_τ)` for which there exists `τ > 0` such that
`F (x_τ, y_τ, λ_τ) = (0, 0, τ e)` and both `y_τ` and `λ_τ` are strictly positive. -/
@[expose] def residualCentralPath
    (F : CentralPathState n m → CentralPathState n m) : Set (CentralPathState n m) :=
  {point | ∃ τ > 0, IsTauCentralPathPoint F τ point}

/-- Membership in `residualCentralPath F` means that the point satisfies the `τ`-central-path
system for some positive parameter `τ`. -/
theorem mem_residualCentralPath_iff
    (F : CentralPathState n m → CentralPathState n m) (point : CentralPathState n m) :
    point ∈ residualCentralPath F ↔
      ∃ τ > 0, IsTauCentralPathPoint F τ point := by
  rfl

/-- Membership in `residualCentralPath F` is equivalent to solving the residual equation
`F point = (0, 0, τ e)` for some `τ > 0` with strictly positive `y`- and `λ`-components. -/
theorem mem_residualCentralPath_iff_exists_target_eq
    (F : CentralPathState n m → CentralPathState n m) (point : CentralPathState n m) :
    point ∈ residualCentralPath F ↔
      ∃ τ > 0,
        F point = CentralPathState.tauTarget τ ∧
          EuclideanSpace.IsStrictlyPositive point.y ∧
          EuclideanSpace.IsStrictlyPositive point.lam := by
  rw [mem_residualCentralPath_iff]
  simp

end PrimalDual
