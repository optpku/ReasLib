module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

universe u

/-- Translating the base point in a half squared norm separates its affine and quadratic terms. -/
theorem InnerProductSpace.half_norm_sub_sq_translate
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u y : E) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
        (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
  have hyx : y - x = (y - u) + (u - x) := by abel
  have hsq :
      ‖y - x‖ ^ (2 : ℕ) =
        ‖y - u‖ ^ (2 : ℕ) + ‖u - x‖ ^ (2 : ℕ) +
          2 * inner ℝ (y - u) (u - x) := by
    rw [hyx, norm_add_sq_real]
    ring
  nlinarith [hsq, real_inner_comm (u - x) (y - u)]
