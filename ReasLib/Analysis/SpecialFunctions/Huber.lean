module

public import Mathlib.Analysis.Normed.Group.Basic

@[expose] public section

universe u

noncomputable section

section

variable {E : Type u} [Norm E]

/-- The radial Huber penalty for a real threshold `ε` equals `‖x‖ ^ 2 / (2 * ε)`
when `‖x‖ ≤ ε` and `‖x‖ - ε / 2` when `ε < ‖x‖`. -/
def huberRadial (ε : ℝ) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ ε then ‖x‖ ^ 2 / (2 * ε) else ‖x‖ - ε / 2

/-- Evaluating the radial Huber penalty gives its defining piecewise formula. -/
theorem huberRadial_apply (ε : ℝ) (x : E) :
    huberRadial ε x =
      if ‖x‖ ≤ ε then ‖x‖ ^ 2 / (2 * ε) else ‖x‖ - ε / 2 :=
  rfl

/-- If `‖x‖ ≤ ε`, the radial Huber penalty equals the quadratic quotient
`‖x‖ ^ 2 / (2 * ε)`. -/
theorem huberRadial_of_norm_le (ε : ℝ) (x : E) (h : ‖x‖ ≤ ε) :
    huberRadial ε x = ‖x‖ ^ 2 / (2 * ε) := by
  simp [huberRadial_apply, h]

/-- If `ε < ‖x‖`, the radial Huber penalty equals the affine expression `‖x‖ - ε / 2`. -/
theorem huberRadial_of_lt_norm (ε : ℝ) (x : E) (h : ε < ‖x‖) :
    huberRadial ε x = ‖x‖ - ε / 2 := by
  simp [huberRadial_apply, not_le_of_gt h]

end

variable {E : Type u} [NormedAddCommGroup E]

/-- For a positive parameter `μ`, the Huber function equals `(1 / (2 * μ)) ‖x‖²` on the
closed ball `‖x‖ ≤ μ` and `‖x‖ - μ / 2` outside that ball. -/
def huber_function (μ : Set.Ioi (0 : ℝ)) : E → ℝ :=
  fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2

/-- Evaluating the Huber function gives its defining piecewise radial formula. -/
@[simp] theorem huber_function_apply (μ : Set.Ioi (0 : ℝ)) (x : E) :
    huber_function μ x =
      if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- The Huber function is the function given by its piecewise radial formula. -/
@[simp] theorem huber_function_def (μ : Set.Ioi (0 : ℝ)) :
    (huber_function μ : E → ℝ) =
      fun x ↦ if ‖x‖ ≤ μ then (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) else ‖x‖ - μ / 2 :=
  rfl

/-- On the closed ball `‖x‖ ≤ μ`, the Huber function agrees with its quadratic branch. -/
theorem huber_function_of_norm_le (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : ‖x‖ ≤ μ) :
    huber_function μ x = (1 / (2 * μ)) * ‖x‖ ^ (2 : ℕ) := by
  simp [huber_function, hx]

/-- Outside the closed ball `‖x‖ ≤ μ`, the Huber function equals `‖x‖ - μ / 2`. -/
theorem huber_function_of_mu_lt_norm (μ : Set.Ioi (0 : ℝ)) {x : E} (hx : μ < ‖x‖) :
    huber_function μ x = ‖x‖ - μ / 2 := by
  simp [huber_function, not_le_of_gt hx]

/-- At a positive threshold `μ`, the Huber function agrees pointwise with the
radial Huber penalty at the underlying real threshold. -/
theorem huber_function_eq_huberRadial (μ : Set.Ioi (0 : ℝ)) (x : E) :
    huber_function μ x = huberRadial (μ : ℝ) x := by
  rw [huber_function_apply, huberRadial_apply, one_div_mul_eq_div]
