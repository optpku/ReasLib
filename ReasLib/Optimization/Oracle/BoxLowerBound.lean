/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.AsymmetricCut
public import ReasLib.Optimization.Oracle.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite-horizon lower bound for exact function values on a box

With fewer than `(d+1)n` queries the error on some admissible objective
is at least `MR` for `d=0`, and at least `MR/(6 * 5^(d-1))` for positive
`d`. No restriction on how the queries are chosen is needed.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type*}
variable {M R ε : ℝ} {n d T : ℕ}

local notation "V" => EuclideanSpace ℝ ι

/-- A globally convex, nonnegative, sup-norm Lipschitz hard instance with
a zero in the box, for a protocol with arbitrary internal state. -/
theorem Protocol.box_instance (q : Protocol ι S) (hM : 0 < M) (hR : 0 < R)
    (ht : T < Fintype.card ι * (d+1)) :
    ∃ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f ∧ Controlled f M ∧
      (∀ y, 0 ≤ f y) ∧ (∀ i, |z i| ≤ R) ∧ f z = 0 ∧
      M * R / budget d ≤ f (q.output (q.run f T)) := by
  obtain ⟨w, hw, hr⟩ := box_ready hM hR d
  exact q.product_lower_bound hM.le (div_pos (mul_pos hM hR) (budget_pos d)) hw hr ht

/-- The logarithmic lower bound from the asymmetric two-slope construction. -/
theorem budget_log (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε)
    (hd : n * d ≤ T) (he : M * R / budget d ≤ ε) :
    (n : ℝ) * Real.log (5 * M * R / (6 * ε)) / Real.log 5 ≤ T := by
  have hb : 5 * M * R / (6 * ε) ≤ (5 : ℝ)^d := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (budget_pos d)] at he
    cases d <;> simp only [budget, pow_zero, pow_succ] at he ⊢ <;> linarith
  have hlog := Real.log_le_log (by positivity) hb
  rw [Real.log_pow] at hlog
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 5))]
  refine (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.log_nonneg (by norm_num))

/-- A second bound keeps the unit coefficient on the natural logarithm
for up to four calls per dimension. -/
theorem budget_first_four (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε)
    (hd : n * d ≤ T) (he : M * R / budget d ≤ ε) :
    (n : ℝ) * min 4 (Real.log (M * R / (8 * ε))) ≤ T := by
  have hd' : (n : ℝ) * d ≤ T := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)).trans hd'
  by_cases h : 4 ≤ d
  · exact min_le_of_left_le (by exact_mod_cast h)
  apply min_le_of_right_le
  rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (budget_pos d)] at he
  have hx : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (27 / 10 : ℝ)^d ≤ Real.exp d := by
    refine (pow_le_pow_left₀ (by norm_num) hx d).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_one]
  have hnum : budget d ≤ 8 * (27 / 10 : ℝ)^d := by
    interval_cases d <;> norm_num [budget]
  have hl := hnum.trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8))
  linarith only [he, mul_le_mul_of_nonneg_left hl hε.le]

end ValueAdversary
