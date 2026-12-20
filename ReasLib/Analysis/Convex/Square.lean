/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# The square as an extended-real convex function

`ERealFunction.square` lifts the real square to the interval `(-∞, +∞]`.
Coercing its values to `EReal` recovers the finite values `x²`, so its effective
domain is the whole real line. The lifted square satisfies the Jensen
inequality on that domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

namespace ERealFunction

/-- The real square, regarded as an extended real, is strictly above `-∞`. -/
theorem square_value_mem_Ioi_bot (x : ℝ) : (⊥ : EReal) < ((x ^ 2 : ℝ) : EReal) :=
  EReal.bot_lt_coe (x ^ 2)

/-- The real square as a function valued in `(-∞, +∞]`. -/
noncomputable def square : ℝ → Set.Ioi (⊥ : EReal) :=
  Function.toERealIoi (fun x : ℝ ↦ x ^ 2)

/-- Coercing the value of the square lift to `EReal` recovers the real square. -/
@[simp] theorem square_apply (x : ℝ) : (square x : EReal) = ((x ^ 2 : ℝ) : EReal) :=
  Function.toERealIoi_apply (fun x : ℝ ↦ x ^ 2) x

/-- The lifted square is Jensen convex on the entire real line, its effective domain. -/
theorem square_isConvexOn_univ : IsConvexOn square Set.univ := by
  refine ⟨Set.univ_nonempty, ?_, ?_⟩
  · simp only [square, Function.effectiveDomain_toEReal, Set.Subset.rfl]
  · intro x hx y hy α hα₀ hα₁
    have hconv : _root_.ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ (2 : ℕ)) :=
      (even_two : Even (2 : ℕ)).convexOn_pow
    have hsq : (α * x + (1 - α) * y) ^ 2 ≤ α * x ^ 2 + (1 - α) * y ^ 2 := by
      simpa only [smul_eq_mul] using
        hconv.2 hx hy hα₀.le (sub_nonneg.mpr hα₁.le) (by rw [add_comm, sub_add_cancel])
    have hcoef : ((1 - α : ℝ) : EReal) = (1 - (α : EReal)) := by
      rw [EReal.coe_sub, EReal.coe_one]
    rw [smul_eq_mul, smul_eq_mul, square_apply, square_apply, square_apply, ← hcoef,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hsq

end ERealFunction
