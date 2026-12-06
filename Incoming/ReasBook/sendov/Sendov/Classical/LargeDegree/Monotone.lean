/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LargeDegreeBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A uniform comparison for the elementary bound

For `n ≥ 5` and `0 ≤ α`, `Sendov.Classical.R_le_U` gives `R n α ≤ U n α` under
`c n α ^ 2 ≤ A n α` and `0 < c n α`. For `n ≥ 101` and `0 ≤ α ≤ 17`,
`Sendov.Classical.U_le_Ut` bounds `U n α` uniformly by the single-variable expression `Ut α`.

Two features of the bound make this cheaper than it looks.

First, the sharp Beta constant collapses.  The exponent is `r = (n-4)/2`, so

  `(r+1)(r+2)(r+3)(r+4) = (n-2) n (n+2) (n+4) / 16`,

and the `n (n-2)` in it cancels the `n (n-2)` in the prefactor of `Sendov.Classical.R` exactly.  The
first tail term is therefore the *rational function*

  `T1 n α = 24 (n-1-2α)² / ((3+α) c⁴ (n-1)(n+2)(n+4))`,

with no factorial-like growth left to control.  (Had the cruder constant `6/r⁴` of the
informal write-up been used, no such cancellation would occur and the corresponding step
would need the degree-8 positivity certificate recorded there.)

Second, the surviving real power can be written using `b = √B`. The second tail term is
`T2 n α = A² n (n-1)(n-2)/(16(3+α)) · b ^ (n-4)` with a *natural* exponent, so the geometric
decay can be run as an ordinary induction on `n` rather than as an estimate on `rpow`.

## The two certificates

At `α = 17` the rational factor `(n-1-2α)²/((n-1)(n+2)(n+4))` increases up to `n ≈ 108`.
A Bernstein certificate on `0 ≤ α ≤ 17` bounds that factor by its degree-`101` value with a
`1%` allowance. Its coefficients are polynomials in the degree offset. The top coefficient
has a negative linear term and is nonnegative by completing the square, since its quadratic
part has negative discriminant. Monotonicity of `c` controls the factor `c⁴` in the denominator.

A second Bernstein certificate with positive coefficients gives the geometric successor comparison.

## Main statements

* `Sendov.Classical.U_eq`: `U` in closed form, `T1 + T2` plus four elementary terms;
* `Sendov.Classical.T1_le`, `Sendov.Classical.T2_le`: the two tail bounds at `n = 101`;
* `Sendov.Classical.U_le_Ut`: `U n α ≤ Ut α` for `n ≥ 101`, where `Ut` involves no `n` and no `rpow`.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.LargeDegree | HigherDerivativeSendov_2026.Sendov.Classical.LargeDegree.Monotone -/
#check (@_root_.Sendov.Classical.U_le_Ut :
  ∀ {n : ℕ} {α : ℝ}, 101 ≤ n → 0 ≤ α → α ≤ 17 → U n α ≤ Ut α)

#check (@_root_.Sendov.Classical.T1 : ℕ → ℝ → ℝ)
#check (@_root_.Sendov.Classical.T2 : ℕ → ℝ → ℝ)

#check (@_root_.Sendov.Classical.c_mono :
  ∀ {α : ℝ} {m n : ℕ}, 2 ≤ m → m ≤ n → 0 ≤ α → c m α ≤ c n α)

#check (@_root_.Sendov.Classical.U_eq :
  ∀ {n : ℕ} {α : ℝ}, 5 ≤ n → 0 ≤ α → c n α ≠ 0 →
    U n α = 1 / 6 + 1 / (4 * (3 + α)) + 1 / (2 * M n) + 1 / (4 * M n * (3 + α))
      + T1 n α + T2 n α)

#check (@_root_.Sendov.Classical.T1_le :
  ∀ {n : ℕ} {α : ℝ}, 101 ≤ n → 0 ≤ α → α ≤ 17 → T1 n α ≤ 101 / 100 * T1 101 α)

#check (@_root_.Sendov.Classical.T2_step :
  ∀ {n : ℕ} {α : ℝ}, 101 ≤ n → 0 ≤ α → α ≤ 17 → T2 (n + 1) α ≤ T2 n α)

#check (@_root_.Sendov.Classical.T2_le :
  ∀ {n : ℕ} {α : ℝ}, 101 ≤ n → 0 ≤ α → α ≤ 17 → T2 n α ≤ T2 101 α)

#check (@_root_.Sendov.Classical.Ut : ℝ → ℝ)

end Sendov.Classical
