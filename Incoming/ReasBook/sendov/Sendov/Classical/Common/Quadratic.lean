/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ReasLib.Algebra.Order.Ring.Quadratic
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Bounds
public import ReasLib.Analysis.SpecialFunctions.ImproperIntegrals
public import ReasLib.Analysis.SpecialFunctions.Pow
import ReasLib.Analysis.SpecialFunctions.QuadraticPowers
public meta import Mathlib.Tactic.Eqns

@[expose] public section

/-!
# The quadratic `1 - 2ct + At²`

Two quadratics drive the whole development, and they are the same object with different
parameters:

* `β(t) = 1 - 2axt + a²t²`, the quantity the blog post's inequalities are stated in;
* `Q n α t = 1 - 2c(α)t + a²t²`, what `β` becomes after `β(1)` is replaced by `α/(3+α)`.

Their nonnegativity under feasibility, chord bound below the vertex, and endpoint bound
above the vertex follow from the same estimates for

  `QQ c A t = 1 - 2ct + At²`,

and `Sendov.Classical.Q n α t = QQ (c n α) (A n α) t` holds by `rfl`.

Feasibility `c² ≤ A` gives nonnegativity for all real `t`, since
`QQ = (1-ct)² + (A-c²)t²`.  The bound `QQ ≤ 1` on `[0,1]` needs only `0 ≤ c` together with
`QQ 1 ≤ 1`: writing `QQ t - 1 = t(At - 2c)`, the value at `t = 1` already gives `A ≤ 2c`, and
then `At ≤ 2c` whether `A` is nonnegative (as `At ≤ A`) or negative (as `At ≤ 0 ≤ 2c`).  That
matters, because `A` is genuinely negative in parts of the range.

## Main statements

* `Real.normalizedQuadratic_nonneg` and `Real.normalizedQuadratic_le_one`;
* `Real.normalizedQuadratic_le_chord` gives `QQ t ≤ 1 - ct` for `t ≥ 0` and `At ≤ c`;
* `Real.normalizedQuadratic_le_at_one` gives `QQ t ≤ QQ 1` for `A ≥ 0`, `c ≤ At`, and `t ≤ 1`.
-/

namespace Sendov

export intervalIntegral (integral_rpow_zero_one)
export Real (continuous_rpow_const)

/-- For a positive base `x`, a real exponent `s` and a natural exponent `m`,
the power with exponent `s + m` factors as `x ^ s * x ^ m`. -/
lemma rpow_add_nat_pos {x : ℝ} (hx : 0 < x) (s : ℝ) (m : ℕ) :
    x ^ (s + (m : ℝ)) = x ^ s * x ^ m :=
  Real.rpow_add_natCast_of_pos hx s m

end Sendov

namespace Sendov.Classical

#check (_root_.Real.normalizedQuadratic : ℝ → ℝ → ℝ → ℝ)

#check (_root_.Sendov.Classical.Q_eq_normalizedQuadratic :
  ∀ (n : ℕ) (α t : ℝ), Q n α t = Real.normalizedQuadratic (c n α) (A n α) t)

#check (_root_.Real.normalizedQuadratic_eq_sq_add :
  ∀ c A t : ℝ, Real.normalizedQuadratic c A t = (1 - c * t) ^ 2 + (A - c ^ 2) * t ^ 2)

#check (_root_.Real.normalizedQuadratic_zero :
  ∀ c A : ℝ, Real.normalizedQuadratic c A 0 = 1)

#check (_root_.Real.normalizedQuadratic_one :
  ∀ c A : ℝ, Real.normalizedQuadratic c A 1 = 1 - 2 * c + A)

/- sendov | Sendov.Classical.Common | HigherDerivativeSendov_2026.Sendov.Classical.Common.Quadratic -/
#check (_root_.Real.normalizedQuadratic_nonneg :
  ∀ {c A : ℝ}, c ^ 2 ≤ A → ∀ t : ℝ, 0 ≤ Real.normalizedQuadratic c A t)

#check (_root_.Real.normalizedQuadratic_le_one :
  ∀ {c A t : ℝ}, 0 ≤ c → Real.normalizedQuadratic c A 1 ≤ 1 →
    0 ≤ t → t ≤ 1 → Real.normalizedQuadratic c A t ≤ 1)

#check (_root_.Real.normalizedQuadratic_le_chord :
  ∀ {c A t : ℝ}, 0 ≤ t → A * t ≤ c → Real.normalizedQuadratic c A t ≤ 1 - c * t)

#check (_root_.Real.normalizedQuadratic_le_at_one :
  ∀ {c A t : ℝ}, 0 ≤ A → c ≤ A * t → t ≤ 1 →
    Real.normalizedQuadratic c A t ≤ Real.normalizedQuadratic c A 1)

#check (_root_.Real.continuous_pow_mul_normalizedQuadratic_rpow :
  ∀ (c A : ℝ) (k : ℕ) {e : ℝ}, 0 ≤ e →
    Continuous (fun t : ℝ => t ^ k * Real.normalizedQuadratic c A t ^ e))

/-- The quadratic `1 - 2ct + At²`. -/
noncomputable def QQ (c A t : ℝ) : ℝ := Real.normalizedQuadratic c A t

/-- Evaluating `QQ` gives the arithmetic expression `1 - 2ct + At²`. -/
lemma QQ_apply (c A t : ℝ) : QQ c A t = 1 - 2 * c * t + A * t ^ 2 := rfl

attribute [eqns QQ_apply] QQ

/-- `Q n α` specializes `QQ` at the coefficients `c n α` and `A n α`. -/
lemma Q_eq_QQ (n : ℕ) (α t : ℝ) : Q n α t = QQ (c n α) (A n α) t :=
  Q_eq_normalizedQuadratic n α t

variable {c A t : ℝ}

/-- Completing the square writes `QQ` as `(1 - ct)² + (A - c²)t²`. -/
lemma QQ_eq (c A t : ℝ) : QQ c A t = (1 - c * t) ^ 2 + (A - c ^ 2) * t ^ 2 :=
  Real.normalizedQuadratic_eq_sq_add c A t

/-- The value of `QQ` at one is `1 - 2c + A`. -/
lemma QQ_one (c A : ℝ) : QQ c A 1 = 1 - 2 * c + A :=
  Real.normalizedQuadratic_one c A

/-- Feasibility `c² ≤ A` makes `QQ` nonnegative at every real `t`. -/
lemma QQ_nonneg (hfeas : c ^ 2 ≤ A) (t : ℝ) : 0 ≤ QQ c A t :=
  Real.normalizedQuadratic_nonneg hfeas t

/-- If `t ≥ 0` and `At ≤ c`, then `QQ` lies below the line `1 - ct`. -/
lemma QQ_le_chord (ht0 : 0 ≤ t) (ht : A * t ≤ c) : QQ c A t ≤ 1 - c * t :=
  Real.normalizedQuadratic_le_chord ht0 ht

/-- If `A ≥ 0`, `c ≤ At`, and `t ≤ 1`, then `QQ` at `t` is at most its value at one. -/
lemma QQ_le_at_one (hA : 0 ≤ A) (ht : c ≤ A * t) (ht1 : t ≤ 1) : QQ c A t ≤ QQ c A 1 :=
  Real.normalizedQuadratic_le_at_one hA ht ht1

/-- For natural `k` and nonnegative real `e`, `t ^ k * QQ c A t ^ e` is continuous on ℝ
and hence interval integrable. -/
lemma continuous_pow_mul_QQ (c A : ℝ) (k : ℕ) {e : ℝ} (he : 0 ≤ e) :
    Continuous fun t : ℝ => t ^ k * QQ c A t ^ e :=
  Real.continuous_pow_mul_normalizedQuadratic_rpow c A k he

end Sendov.Classical
