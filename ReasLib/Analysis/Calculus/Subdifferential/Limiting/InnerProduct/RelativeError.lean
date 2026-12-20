/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal

/-!
# Subgradient relative error along iterates

For an objective with values in the reals extended by positive infinity,
the relative error condition selects a limiting subgradient at every
iterate in the effective domain. At each successor iterate its norm is
bounded by the preceding step length times one common positive constant.

Equivalently, the initial iterate has a limiting subgradient, and at each
successor one can choose a subgradient satisfying the bound with the same
constant.
-/

public section

universe u

namespace Function

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An objective `Ψ` has relative error along `z` if there is a limiting subgradient
on the effective domain at each iterate and the norm of each successor subgradient
is bounded by the step length times one positive constant. -/
@[expose] def HasSubgradientRelativeError (Ψ : E → WithTop ℝ) (z : ℕ → E) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ w : ℕ → E, ∀ k : ℕ,
    w k ∈ Subdifferential.limitingOnDomain Ψ (z k) ∧
      ‖w (k + 1)‖ ≤ ρ * ‖z (k + 1) - z k‖

/-- Relative error is equivalent to having a limiting subgradient on the effective domain
at `z 0` and, at each successor, one whose norm is bounded by the step length times
a common positive constant. -/
theorem hasSubgradientRelativeError_iff (Ψ : E → WithTop ℝ) (z : ℕ → E) :
    HasSubgradientRelativeError Ψ z ↔
      (Subdifferential.limitingOnDomain Ψ (z 0)).Nonempty ∧
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : ℕ,
          ∃ v ∈ Subdifferential.limitingOnDomain Ψ (z (k + 1)),
            ‖v‖ ≤ ρ * ‖z (k + 1) - z k‖ := by
  unfold HasSubgradientRelativeError
  constructor
  · -- The sequence gives the initial witness and each successor with the same coefficient.
    rintro ⟨ρ, hρ, w, hw⟩
    refine ⟨⟨w 0, (hw 0).1⟩, ρ, hρ, ?_⟩
    intro k
    exact ⟨w (k + 1), (hw (k + 1)).1, (hw k).2⟩
  · -- Fix the coefficient before choosing the witnesses for the successor indices.
    rintro ⟨⟨initial, hInitial⟩, ρ, hρ, hSucc⟩
    let w (k : ℕ) : E := Nat.casesOn k initial (fun j ↦ Classical.choose (hSucc j))
    refine ⟨ρ, hρ, w, fun k ↦ ⟨?_, ?_⟩⟩
    · -- Use the initial membership at zero and the chosen membership at successors.
      cases k with
      | zero => exact hInitial
      | succ j => exact (Classical.choose_spec (hSucc j)).1
    · -- The bound uses the very same chosen witness as the successor membership.
      exact (Classical.choose_spec (hSucc k)).2

end Function
