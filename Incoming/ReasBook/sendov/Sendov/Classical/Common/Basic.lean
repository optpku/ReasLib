/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds

/-!
# Basic properties of the quantities in the finite-range claim

Elementary facts about `Sendov.Classical.M`, `Sendov.Classical.A`, `Sendov.Classical.c` and
`Sendov.Classical.Q` used by the degree-specific arguments.

* `Sendov.Classical.Q_nonneg`: the feasibility constraint `c ^ 2 ≤ A` makes both terms of the
  completed-square expression nonnegative. This ensures a nonnegative base for the real power
  `Q ^ ((n-4)/2)` in `Sendov.Classical.R`.
* `Sendov.Classical.Q_one`: `Q n α 1 = α / (3 + α)`, the value `B` prescribed by the simplified polar
  inequality of the blog post.  Since `Q n α 1 = 1 - 2 * c n α + A n α`, this pins down
  `A - 2 * c = B - 1 < 0`, which is what gives `Sendov.Classical.Q_le_one`.

The completed square for `Q` comes from `β(t) = (1 - a x t) ^ 2 + a² t² (1 - x²)` in the
blog post. The simplified polar inequality is `β(1) < α / (3 + α)`. For degree batches whose
range extends past `(n₀-1)/2`, the coefficient `A n₀ α` can be negative. The factorization
`Q t - 1 = t (A t - 2c)` gives the interval bound for both signs of `A`.

The polynomial certificates use the consequence `α ≤ M n / 2` of feasibility. On
`0 ≤ α ≤ min 17 ((n-1)/2)`, the numerical upper bounds for `R n α` stay below `0.856`
for `5 ≤ n ≤ 97`. This permits the numerical step to leave the feasible region's quartic
boundary implicit. The odd-degree estimate `Sendov.Classical.integral_rpow_le` uses the full
constraint `c ^ 2 ≤ A` to ensure `0 ≤ Q n α t` on `[0,1]`. The weaker half-degree bound
is used when passing from the resulting rational function to polynomial positivity. The
even-degree moment identity `Sendov.Classical.integral_moment` holds without feasibility.
-/

namespace Sendov.Classical

#check (@_root_.Sendov.Classical.M_pos : ∀ {n : ℕ}, 2 ≤ n → 0 < M n)

#check (@_root_.Sendov.Classical.three_add_pos : ∀ {α : ℝ}, 0 ≤ α → (0 : ℝ) < 3 + α)

#check (_root_.Sendov.Classical.Q_eq : ∀ (n : ℕ) (α t : ℝ),
  Q n α t = (1 - c n α * t) ^ 2 + (A n α - c n α ^ 2) * t ^ 2)

#check (@_root_.Sendov.Classical.A_nonneg : ∀ {n : ℕ} {α : ℝ},
  c n α ^ 2 ≤ A n α → 0 ≤ A n α)

#check (@_root_.Sendov.Classical.alpha_le_half_M : ∀ {n : ℕ} {α : ℝ},
  2 ≤ n → c n α ^ 2 ≤ A n α → α ≤ M n / 2)

/- sendov | Sendov.Classical.Common | HigherDerivativeSendov_2026.Sendov.Classical.Common.Basic -/
#check (@_root_.Sendov.Classical.Q_nonneg : ∀ {n : ℕ} {α : ℝ},
  c n α ^ 2 ≤ A n α → ∀ (t : ℝ), 0 ≤ Q n α t)

#check (@_root_.Sendov.Classical.Q_one : ∀ {n : ℕ} {α : ℝ},
  2 ≤ n → 0 ≤ α → Q n α 1 = α / (3 + α))

#check (@_root_.Sendov.Classical.Q_le_one : ∀ {n : ℕ} {α t : ℝ},
  2 ≤ n → 0 ≤ α → 0 ≤ c n α → 0 ≤ t → t ≤ 1 → Q n α t ≤ 1)

#check (@_root_.Sendov.Classical.c_pos_of_le_half_M : ∀ {n : ℕ} {α : ℝ},
  2 ≤ n → 0 ≤ α → α ≤ M n / 2 → 0 < c n α)

#check (@_root_.Sendov.Classical.R_le_of_integral_le : ∀ {n : ℕ} {α : ℝ},
  2 ≤ n → 0 ≤ α → ∀ {J : ℝ},
  (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2)) ≤ J →
    R n α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α)) +
      A n α ^ 2 * n * M n * ((n : ℝ) - 2) / (4 * (3 + α)) * J)

end Sendov.Classical
