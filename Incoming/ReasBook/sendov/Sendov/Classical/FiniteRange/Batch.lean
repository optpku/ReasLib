/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds

/-!
# Batching adjacent degrees

Every term of `Sendov.Classical.R` is monotone in `n`, and the directions cooperate: the elementary
part decreases, the prefactor increases, and the moment decreases.  So for a whole range of
degrees `n₀ ≤ n ≤ n₁` one bound suffices,

  `R n α ≤ base n₀ α + pref n₁ α * I n₀ α`,

needing one moment and one certificate for the batch rather than one per degree.

The key identity is

  `Q (n+1) α t = Q n α t - (2α / (n(n-1))) * t * (1-t)`,

so `Q` decreases with `n` on `[0,1]`; combined with `Q ≤ 1` and the exponent `(n-4)/2`
increasing, the moment decreases too.

This pays most where it costs most.  Batch sizes track the slack in `R n α`, which is
smallest near its maximum at `n = 53` and grows away from it, so the expensive high degrees
batch into the largest groups: measured, `n ∈ [62,97]` costs 12.5× less batched, against 2.8×
in the tight middle.  Note also that the certificate's degree is set by `n₀`, the *smallest*
member, so a batch is cheaper than any single degree it covers except the first.

## Main statements

* `Sendov.Classical.Q_succ_sub`: the identity above;
* `Sendov.Classical.Q_anti`: `Q` decreases with `n` on `[0,1]`;
* `Sendov.Classical.A_mono`: `A` increases with `n`.
-/

namespace Sendov.Classical

#check (_root_.Sendov.Classical.M_mono :
  ∀ {m n : ℕ}, m ≤ n → M m ≤ M n)

#check (_root_.Sendov.Classical.A_mono :
  ∀ {α : ℝ} {m n : ℕ}, 2 ≤ m → m ≤ n → 0 ≤ α → A m α ≤ A n α)

#check (_root_.Sendov.Classical.Q_succ_sub :
  ∀ {α : ℝ} (n : ℕ), 2 ≤ n → 0 ≤ α → ∀ t : ℝ,
    Q (n + 1) α t = Q n α t - (2 * α / ((n : ℝ) * ((n : ℝ) - 1))) * t * (1 - t))

#check (_root_.Sendov.Classical.Q_anti :
  ∀ {α t : ℝ} {m n : ℕ}, 2 ≤ m → m ≤ n → 0 ≤ α → 0 ≤ t → t ≤ 1 →
    Q n α t ≤ Q m α t)

/-! ### The batch bound -/

/- For `0 ≤ x ≤ 1`, including `x = 0`, the original comparison for `0 < z ≤ y`
follows by applying this comparison to `le_of_lt hz`, where `hz : 0 < z`. -/
#check (_root_.Real.rpow_le_rpow_of_exponent_ge' :
  ∀ {x y z : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ z → z ≤ y → x ^ y ≤ x ^ z)

#check (_root_.Sendov.Classical.integral_anti :
  ∀ {α : ℝ} {m n : ℕ}, 5 ≤ m → m ≤ n → 0 ≤ α → 0 ≤ c m α →
    c n α ^ 2 ≤ A n α →
    (∫ t in (0 : ℝ)..1, t ^ 3 * Q n α t ^ (((n : ℝ) - 4) / 2))
      ≤ ∫ t in (0 : ℝ)..1, t ^ 3 * Q m α t ^ (((m : ℝ) - 4) / 2))

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Batch

The elementary terms and moment come from the least degree `n₀`, and the prefactor
comes from the greatest degree `n₁`. Feasibility propagates upward in degree, so
feasibility at `n` cannot supply it at `n₀`. For `n₀ < 36`, the parameter bound
`α ≤ 17` alone also does not provide feasibility at `n₀`. Instead the bound uses
`0 ≤ c n₀ α` together with `Q n₀ ≥ Q n ≥ 0` on the unit interval.
-/
#check (_root_.Sendov.Classical.R_le_batch :
  ∀ {α : ℝ} {n₀ n n₁ : ℕ}, 5 ≤ n₀ → n₀ ≤ n → n ≤ n₁ → 0 ≤ α →
    0 ≤ c n₀ α → c n α ^ 2 ≤ A n α →
    R n α ≤ 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n₀) + 1 / (4 * M n₀ * (3 + α))
      + A n₁ α ^ 2 * n₁ * M n₁ * ((n₁ : ℝ) - 2) / (4 * (3 + α))
        * ∫ t in (0 : ℝ)..1, t ^ 3 * Q n₀ α t ^ (((n₀ : ℝ) - 4) / 2))

end Sendov.Classical
