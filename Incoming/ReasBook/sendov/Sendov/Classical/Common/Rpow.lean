/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ReasLib.Analysis.SpecialFunctions.ImproperIntegrals
import ReasLib.Analysis.SpecialFunctions.Pow

/-!
# Real powers, shared by both ranges

The exponent `(n-4)/2` in `Sendov.Classical.R` is a real exponent, so both halves of the development —
the finite range and the large-degree argument — manipulate `Real.rpow`, and both need the
integrand `t ^ 3 * Q ^ e` to be continuous in order to integrate it.  Those facts have no
connection to either strategy, so both ranges use the same real-power API.

In particular:

* the finite range uses `Sendov.Classical.continuous_rpow_integrand` to compare integrals in
  `Sendov.Classical.integral_rpow_le`, and the large-degree argument needs the same fact to split
  `∫₀¹` at the vertex of `Q`;
* `Real.rpow_add_natCast_of_pos` is used by the Beta integral, and the same splitting of a real
  power into a real and a natural part is what turns `B ^ ((n-4)/2)` into `B ^ k * √B` in
  the large-degree reduction.
-/

@[expose] public section

namespace Sendov.Classical

open MeasureTheory

#check (_root_.intervalIntegral.integral_rpow_zero_one :
  ∀ {s : ℝ}, -1 < s → (∫ x in (0 : ℝ)..1, x ^ s) = 1 / (s + 1))

#check (_root_.Real.rpow_add_natCast_of_pos :
  ∀ {x : ℝ}, 0 < x → ∀ (s : ℝ) (m : ℕ), x ^ (s + (m : ℝ)) = x ^ s * x ^ m)

#check (_root_.Real.continuous_rpow_const :
  ∀ {e : ℝ}, 0 ≤ e → Continuous (fun x : ℝ => x ^ e))

/- sendov | Sendov.Classical.Common | HigherDerivativeSendov_2026.Sendov.Classical.Common.Rpow -/
#check (_root_.Sendov.Classical.continuous_rpow_integrand :
  ∀ (n : ℕ) (α : ℝ) {e : ℝ}, 0 ≤ e → Continuous (fun t : ℝ => t ^ 3 * Q n α t ^ e))

/- For a base in `(0, 1]`, real powers decrease in the exponent.
This removes the factor `√B` from `B ^ (k + 1/2)` in an upper bound. -/
#check (_root_.Real.rpow_le_rpow_of_exponent_ge :
  ∀ {x s t : ℝ}, 0 < x → x ≤ 1 → t ≤ s → x ^ s ≤ x ^ t)

/-- `∫₀¹ xˢ dx = 1/(s+1)` for `s > -1`. -/
lemma integral_rpow_zero_one {s : ℝ} (hs : -1 < s) :
    (∫ x in (0 : ℝ)..1, x ^ s) = 1 / (s + 1) :=
  intervalIntegral.integral_rpow_zero_one hs

/-- `x ^ (s + m) = x ^ s * x ^ m` for positive `x` and a natural `m`. -/
lemma rpow_add_nat_pos {x : ℝ} (hx : 0 < x) (s : ℝ) (m : ℕ) :
    x ^ (s + (m : ℝ)) = x ^ s * x ^ m :=
  Real.rpow_add_natCast_of_pos hx s m

/-- `fun x ↦ x ^ e` is continuous on all of `ℝ` for a nonnegative real exponent `e`.  The
exponent must be nonnegative: at `e < 0` the function blows up at the origin. -/
lemma continuous_rpow_const {e : ℝ} (he : 0 ≤ e) : Continuous fun x : ℝ => x ^ e :=
  Real.continuous_rpow_const he

/-- The integrand of `Sendov.Classical.R` is continuous, hence interval integrable.  Needed wherever an
integral involving `Q ^ e` is split or compared. -/
lemma continuous_integrand (n : ℕ) (α : ℝ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ 3 * Q n α t ^ e :=
  continuous_rpow_integrand n α he

end Sendov.Classical
