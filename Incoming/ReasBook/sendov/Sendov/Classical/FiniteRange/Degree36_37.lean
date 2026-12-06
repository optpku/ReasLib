/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degree36To37

/-!
# The batch 36 to 37

`Sendov.Classical.R_le_batch` compares the bounds for both degrees using the
degree-36 elementary terms and exponent-16 moment together with the degree-37
prefactor. A degree-34 Bernstein expansion certifies the strict gap on `[0, 17]`.

The comparison requires feasibility at the input degree and nonnegativity of
`c 36 α`. The sign at degree 36 follows from the explicit bounds `0 ≤ α ≤ 17`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree36_37
Terence Tao's strict classical Sendov bound for degrees 36 and 37. -/
#check (Sendov.Classical.B36_37.finite_range :
  ∀ {n : ℕ}, 36 ≤ n → n ≤ 37 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
