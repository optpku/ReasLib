/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EvenDegreeBounds

/-!
# The batch 26 to 27

`Sendov.Classical.R_le_batch` bounds every `R n α` for `26 ≤ n ≤ 27` using the
elementary part and weighted moment at degree 26 and the prefactor at degree 27.
One moment and one certificate serve both degrees. The least degree sets the
moment exponent to 11 and the certificate degree to 24.

Feasibility at `n` gives `α ≤ M n / 2 ≤ 13`. On `[0, 13]`, the coefficient
`c 26 α` is nonnegative, as required at the lower endpoint of the comparison,
and the Bernstein certificate is strictly positive. The comparison uses this
sign condition at degree 26 and feasibility at the actual degree `n`.
-/

namespace Sendov.Classical

/- sendov | Sendov.Classical.FiniteRange | HigherDerivativeSendov_2026.Sendov.Classical.FiniteRange.Degree26_27 -/
#check (_root_.Sendov.Classical.finite_range_26_27 :
  ∀ {n : ℕ}, 26 ≤ n → n ≤ 27 → ∀ {α : ℝ},
    0 ≤ α → α ≤ 17 → c n α ^ 2 ≤ A n α → R n α < 1)

namespace B26_27

/-- The strict classical Sendov bound for feasible parameters in degrees 26 and 27. -/
public theorem finite_range {n : ℕ} (h0 : 26 ≤ n) (h1 : n ≤ 27) {α : ℝ}
    (hα : 0 ≤ α) (_hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 :=
  finite_range_26_27 h0 h1 hα _hα' hfeas

end B26_27

end Sendov.Classical
