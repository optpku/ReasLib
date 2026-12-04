/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.MeanInequalities

/-!
# Young's inequality and the weighted Kantorovich inequality

Young's inequality bounds the product of two nonnegative real numbers
using powers whose exponents have reciprocals summing to one. The
weighted Kantorovich inequality bounds the product of the weighted mean
of positive numbers and the weighted mean of their reciprocals. The
bound depends only on the endpoints of an interval containing the
numbers, and the proof uses the secant bound for the reciprocal function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 7.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

namespace Real

/-- Young's inequality for nonnegative real bases `x` and `y` when the real exponents
satisfy `1 < p` and the reciprocal identity `p⁻¹ + q⁻¹ = 1`. -/
public theorem young_inequality_of_inv_add_inv_eq_one {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) :
    x * y ≤ x ^ p / p + y ^ q / q :=
  Real.young_inequality_of_nonneg hx hy (Real.holderConjugate_iff.mpr ⟨hp, hpq⟩)

end Real
