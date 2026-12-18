/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A sum-of-squares certificate for the Wood function
-/

@[expose] public section

noncomputable section

namespace Wood

local notation "X" => EuclideanSpace ℝ (Fin 4)

def objective (x : X) : ℝ :=
  100 * (x 0^2 - x 1)^2 + (x 0-1)^2 + (x 2-1)^2 + 90 * (x 2^2 - x 3)^2 +
    10.1 * ((x 1-1)^2 + (x 3-1)^2) + 19.8 * (x 1-1) * (x 3-1)

theorem squares (x : X) :
    objective x = 100 * (x 0^2 - x 1)^2 + (x 0-1)^2 + (x 2-1)^2 +
      90 * (x 2^2 - x 3)^2 + 10 * (x 1 + x 3 - 2)^2 + 0.1 * (x 1 - x 3)^2 := by
  unfold objective
  ring

theorem error_bound (x : X) :
    (x 0-1)^2 + (x 2-1)^2 + 0.2 * ((x 1-1)^2 + (x 3-1)^2) ≤ objective x := by
  rw [squares]
  linarith only [sq_nonneg (x 0^2-x 1),sq_nonneg (x 2^2-x 3),sq_nonneg (x 1+x 3-2)]

theorem nonneg (x : X) : 0 ≤ objective x := by
  linarith only [error_bound x, sq_nonneg (x 0-1),sq_nonneg (x 1-1),
    sq_nonneg (x 2-1),sq_nonneg (x 3-1)]

theorem zero_iff (x : X) : objective x = 0 ↔
    x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 ∧ x 3 = 1 := by
  constructor
  · intro h
    have he := error_bound x
    rw [h] at he
    have ha := sq_nonneg (x 0-1)
    have hb := sq_nonneg (x 1-1)
    have hc := sq_nonneg (x 2-1)
    have hd := sq_nonneg (x 3-1)
    refine ⟨?_,?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith
  · rintro ⟨h₀,h₁,h₂,h₃⟩
    rw [objective,h₀,h₁,h₂,h₃]
    ring

end Wood
