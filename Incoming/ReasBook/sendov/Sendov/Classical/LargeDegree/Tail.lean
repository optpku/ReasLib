/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.TailBounds

/-!
# The tail bound

The large-degree argument replaces the integral in `Sendov.Classical.R` by an elementary bound.

  `∫₀¹ t³ Q^r dt ≤ 6 / (c⁴ (r+1)(r+2)(r+3)(r+4)) + Bʳ / 4`.

The general chord split for a normalized quadratic and weight `t^k` is
`Real.integral_normalizedQuadratic_le_chord_add_tail`. The `α ≤ 17` argument uses
`k = 1`. Here `Real.integral_cube_mul_normalizedQuadratic_le_tail` evaluates the
chord term for `k = 3`. The Sendov specialization uses
`Q n α t = Real.normalizedQuadratic (c n α) (A n α) t` and
`B = Q n α 1 = α / (3 + α)`. When `c > 0`, the bound `c ≤ 1` places the chord's
zero `1/c` at or beyond `1`.

The resulting `U` is the elementary expression in (11) of the informal write-up
with the sharper Beta constant `6 / ((r+1)(r+2)(r+3)(r+4))` in place of `6/r⁴`.
For `101 ≤ n` and `0 ≤ α ≤ 17`, the lower bound `81 / 200 ≤ c n α` is (3)
of the write-up. The comparison `R ≤ U` leaves only elementary inequalities in
`α` and `n` for the rest of the large-degree argument.
-/

namespace Sendov.Classical

open MeasureTheory

/- sendov | Sendov.Classical.LargeDegree | HigherDerivativeSendov_2026.Sendov.Classical.LargeDegree.Tail -/
#check (_root_.Sendov.Classical.integral_le_tail :
  ∀ {n : ℕ} {α : ℝ}, 2 ≤ n → 0 ≤ α → c n α ^ 2 ≤ A n α →
    0 < c n α → ∀ {r : ℝ}, 0 < r →
      (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ r)
        ≤ 6 / (c n α ^ 4 * ((r + 1) * (r + 2) * (r + 3) * (r + 4)))
          + (α / (3 + α)) ^ r / 4)

#check (_root_.Sendov.Classical.c_le_one :
  ∀ {n : ℕ} {α : ℝ}, 2 ≤ n → 0 ≤ α → c n α ≤ 1)

#check (_root_.Sendov.Classical.U : ℕ → ℝ → ℝ)

#check (_root_.Sendov.Classical.c_ge_of_large :
  ∀ {n : ℕ} {α : ℝ}, 101 ≤ n → 0 ≤ α → α ≤ 17 → 81 / 200 ≤ c n α)

#check (_root_.Sendov.Classical.R_le_U :
  ∀ {n : ℕ} {α : ℝ}, 5 ≤ n → 0 ≤ α → c n α ^ 2 ≤ A n α → 0 < c n α →
    R n α ≤ U n α)

end Sendov.Classical
