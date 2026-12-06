/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LargeDegreeConclusion

/-!
# The large-degree claim

`Sendov.Classical.U_le_Ut` removed the degree from the bound; what is left is the single inequality
`Ut α < 1` on `0 ≤ α ≤ 17`, and then `R n α < 1` for `n ≥ 101` under the feasibility
inequality `c n α ^ 2 ≤ A n α`.

`Ut` is a rational function of `α` times `(α/(3+α)) ^ 48`, so multiplying by

  `D = 865200 · (3+α) ^ 49 · γ ^ 4`,   `γ = 300 + 47α - α²`,

which is positive on `[0,17]`, turns the claim into positivity of the single polynomial
`F = D (1 - Ut)` of degree `58`.  The two closed forms used are

  `c 101 α = γ / (100 (3+α))`,
  `T1 101 α = 1600000 (100-2α)² (3+α)³ / (721 γ⁴)`.

A Bernstein certificate on `[0,17]` settles it: all 59 coefficients of `F` in the basis
`α^m (17-α)^(58-m)` are positive. The term with `m = 0` gives strict positivity for
`0 ≤ α < 17`, and the term with `m = 58` gives strict positivity at `α = 17`. The
sharp Beta constant allows a single certificate for the full interval.

## Why the multiplication is distributed by hand

`D (1 - Ut)` must not be handed to `field_simp`: it would clear `(3+α) ^ 49` and `γ ⁴` from
both sides at once, leaving `ring` a degree-115 identity that it does not close.  `D` already
*contains* exactly those denominators, so each of the six terms of `Ut` cancels against it
separately.  Doing that first (`Sendov.Classical.Ut_lt_one`, steps `t1`–`t6`, and `h48` for the `48`-th
power) keeps every `ring` call at degree at most `62`, which is the same size as the
certificate identity itself. The factor `865200` gives the scaled terms explicit polynomial
forms. The sixth carries the rational scalar `21627837 / 4`.

## Main statements

* `Sendov.Classical.Ut_lt_one`: `Ut α < 1` on `0 ≤ α ≤ 17`;
* `Sendov.Classical.large_degree`: `R n α < 1` for `n ≥ 101`, `0 ≤ α ≤ 17`,
  and `c n α ^ 2 ≤ A n α`.
-/

/- sendov | Sendov.Classical.LargeDegree | HigherDerivativeSendov_2026.Sendov.Classical.LargeDegree.Endgame
Tao's strict large-degree bound for the classical Sendov reduction.
-/
#check (@_root_.Sendov.Classical.large_degree :
  ∀ {α : ℝ} {n : ℕ}, 101 ≤ n → 0 ≤ α → α ≤ 17 →
    _root_.Sendov.Classical.c n α ^ 2 ≤ _root_.Sendov.Classical.A n α →
      _root_.Sendov.Classical.R n α < 1)

#check (@_root_.Sendov.Classical.Ut_lt_one :
  ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 → _root_.Sendov.Classical.Ut α < 1)
