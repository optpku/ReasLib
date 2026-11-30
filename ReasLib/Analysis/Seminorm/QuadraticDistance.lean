module

public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Tactic.Ring

public section

noncomputable section

universe u

namespace Seminorm

section QuadraticDistance

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The quadratic prox function centered at `x₀` attached to the seminorm `p`. -/
@[expose] def quadraticDistanceTo (p : Seminorm ℝ E) (x0 : E) : E → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * p (x - x0) ^ (2 : ℕ)

/-- Evaluating `p.quadraticDistanceTo x₀` recovers the centered quadratic formula
`(1 / 2) p(x - x₀)^2`. -/
@[simp] theorem quadraticDistanceTo_apply
    (p : Seminorm ℝ E) (x0 x : E) :
    p.quadraticDistanceTo x0 x = (1 / 2 : ℝ) * p (x - x0) ^ (2 : ℕ) :=
  rfl

end QuadraticDistance

end Seminorm

section QuadraticDistance

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Euclidean prox function centered at `x₀` is the seminorm-centered quadratic
prox function for the ambient norm. -/
abbrev quadraticDistanceTo (x0 : E) : E → ℝ :=
  (normSeminorm ℝ E).quadraticDistanceTo x0

/-- Evaluating `quadraticDistanceTo x₀` gives the formula
`(1 / 2) ‖x - x₀‖²`. -/
@[simp] theorem quadraticDistanceTo_apply (x0 x : E) :
    quadraticDistanceTo x0 x = (1 / 2 : ℝ) * ‖x - x0‖ ^ (2 : ℕ) := by
  simp [quadraticDistanceTo, Seminorm.quadraticDistanceTo]

/-- Doubling `quadraticDistanceTo x₀ x` recovers the squared Euclidean distance `‖x - x₀‖²`. -/
theorem two_mul_quadraticDistanceTo (x0 x : E) :
    2 * quadraticDistanceTo x0 x = ‖x - x0‖ ^ (2 : ℕ) := by
  -- Expand the prox term once and simplify the scalar prefactor.
  rw [quadraticDistanceTo_apply]
  ring

-- Proof sketch: rewrite `2 * quadraticDistanceTo x0 xStar` as `‖xStar - x0‖²`, use symmetry of
-- the norm, and pass from the squared-distance bound to the norm bound.
/-- In the Euclidean prox choice `d(x) = (1 / 2) ‖x - x₀‖²`, the estimate
`‖v_k - x^*‖² ≤ 2 d(x^*)` yields the explicit radius bound `‖v_k - x^*‖ ≤ ‖x₀ - x^*‖`. -/
theorem euclidean_prox_radius_bound
    (x0 xStar : E) (v : ℕ → E)
    (hv : ∀ k : ℕ, ‖v k - xStar‖ ^ (2 : ℕ) ≤ 2 * quadraticDistanceTo x0 xStar) (k : ℕ) :
    ‖v k - xStar‖ ≤ ‖x0 - xStar‖ := by
  -- Normalize the right-hand side to a plain squared norm centered at `x0`.
  have hsq : ‖v k - xStar‖ ^ (2 : ℕ) ≤ ‖x0 - xStar‖ ^ (2 : ℕ) := by
    rw [two_mul_quadraticDistanceTo] at hv
    simpa [norm_sub_rev] using hv k
  -- Compare nonnegative square roots via the standard ordered-ring inequality.
  exact le_of_sq_le_sq hsq (norm_nonneg (x0 - xStar))

end QuadraticDistance

end
