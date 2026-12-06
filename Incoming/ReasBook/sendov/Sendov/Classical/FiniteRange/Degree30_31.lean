/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees30To31

/-!
# The batch 30 to 31

`Sendov.Classical.R_le_batch` uses the elementary part and weighted moment at degree 30
and the prefactor at degree 31. Feasibility at the actual degree bounds `α` by 15,
which gives `c 30 α ≥ 0` as required by the batch comparison.

The thirteenth moment at degree 30 gives a residual polynomial of degree 28. Multiplication
by `15 ^ 28` expresses it as a positive linear combination of the Bernstein terms
`α ^ j * (15 - α) ^ (28 - j)`, yielding strict positivity on `[0, 15]`.
-/

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree30_31
Terence Tao's strict numerical bound for the classical Sendov reduction in degrees 30 and 31. -/
#check (_root_.Sendov.Classical.B30_31.finite_range :
  ∀ {n : ℕ}, 30 ≤ n → n ≤ 31 → ∀ {α : ℝ}, 0 ≤ α → α ≤ 17 →
    Sendov.Classical.c n α ^ 2 ≤ Sendov.Classical.A n α → Sendov.Classical.R n α < 1)
