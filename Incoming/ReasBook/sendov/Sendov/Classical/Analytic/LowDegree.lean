/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PolarMoments

/-!
# The low-degree branch: degrees `2 ≤ n ≤ 5`

The high-degree argument relaxes the branch point `(⋆)`,

  `1 ≤ ∫₀¹ ∏ⱼ ‖a + t(1-a²)qⱼ‖ dt`,

by AM–GM to the raw polar inequality `(1Q)`, and then needs the origin channel as well.  In low
degree none of that is necessary: bounding each factor of `(⋆)` by the *scalar*
`X(t) = a + (1-a²)t` already contradicts itself.

Writing `m = n - 1` for the number of non-distinguished zeroes and `J_m(a) = ∫₀¹ X(t)^m dt`,
the branch point gives `1 ≤ J_m(a)` while a direct computation gives `J_m(a) < 1` for
`0 < a < 1` and `1 ≤ m ≤ 4`.  The computation is done once, at `m = 4`:

  `1 - J₄(a) = ((1-a)³(1+a)/5)(a⁴ - 3a³ + 3a + 4)`,

whose last factor is `2 + 3a + (1-a)(2 + 2a + a²(2-a)) > 0`; the smaller exponents are dominated
by `X^m ≤ 1 - m/4 + (m/4)X⁴`, four instances of weighted AM–GM that factor as squares.

Note the off-by-one: `m ≤ 4` is degree `n ≤ 5`, so this branch covers degree five as well.  All
strictness comes from `a < 1`; at `a = 1` one has `J_m(1) = 1`, matching the regular-polygon
equality examples.

## Main statements

* `Sendov.Classical.low_degree_contradiction`: `(⋆)` is contradictory for `2 ≤ n ≤ 5`;
* `Sendov.Classical.polarMoment_lt_one`: `J_m(a) < 1` for `0 < a < 1` and `1 ≤ m ≤ 4`.
-/

/- sendov | Sendov.Classical.Analytic | HigherDerivativeSendov_2026.Sendov.Classical.Analytic.LowDegree -/
#check (_root_.Sendov.Classical.low_degree_contradiction :
  ∀ {n : ℕ}, 2 ≤ n → n ≤ 5 → ∀ {a : ℝ}, 0 < a → a < 1 → ∀ {q : Multiset ℂ},
    q.card = n - 1 → (∀ v ∈ q, ‖v‖ ≤ 1) →
    (1 ≤ ∫ t in (0 : ℝ)..1,
      (q.map (fun v => ‖(a : ℂ) + (t : ℂ) * (1 - (a : ℂ) ^ 2) * v‖)).prod) → False)

#check (_root_.Sendov.Classical.polarMoment_lt_one :
  ∀ {a : ℝ}, 0 < a → a < 1 → ∀ {m : ℕ}, 1 ≤ m → m ≤ 4 →
    _root_.Sendov.Classical.polarMoment m a < 1)
