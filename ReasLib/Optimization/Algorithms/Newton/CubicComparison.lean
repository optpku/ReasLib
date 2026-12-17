/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A strong-convexity comparison for cubic regularization

Write `q = 2 K² (f(x) - f*) / σ³` and `u = K ‖x - x*‖ / σ`, with
`K` an upper bound for half the sum of the cubic model parameter and
the Hessian Lipschitz constant. Trials along the segment to the minimizer
yield `Comparison`. We can use any radius bound `u ≤ s²` with `s⁴ ≤ q`.
-/

public section

namespace CubicComparison

/-- The old gap and distance, and the new gap. -/
@[expose] def Comparison (q u r : ℝ) : Prop :=
  ∀ a ∈ Set.Icc (0 : ℝ) 1,
    r ≤ (1 - a) * q - a * (1 - a) * u ^ 2 + (2 / 3) * a ^ 3 * u ^ 3

variable {q u r s b : ℝ}

theorem Comparison.antitone (h : Comparison q u r) : r ≤ q := by
  simpa using h 0 ⟨le_rfl, zero_le_one⟩

theorem Comparison.full (h : Comparison q u r) : r ≤ (2 / 3) * u ^ 3 := by
  simpa using h 1 ⟨zero_le_one, le_rfl⟩

/-- An upper bound for the comparison polynomial at a damped trial. -/
private theorem polynomial {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (hb : 0 < b)
    (hs : s ^ 4 ≤ q) (he : 2 * b ^ 2 * s ^ 6 = q + s ^ 4) :
    (1 - b / c) * q - (b / c) * (1 - b / c) * ((c * s) ^ 2) ^ 2 +
        (2 / 3) * (b / c) ^ 3 * ((c * s) ^ 2) ^ 3 ≤
      q - 2 / 3 * b * (q + s ^ 4) + b ^ 2 * s ^ 4 := by
  have hq : 0 ≤ q := le_trans (by positivity) hs
  have h₁ : 1 - c ^ 3 ≤ 3 * (1 - c) := by
    nlinarith only [mul_nonneg (sq_nonneg (1 - c)) (show 0 ≤ 2 + c by linarith)]
  have h₂ : (1 - c ^ 3) * (s ^ 4 - 2 / 3 * b ^ 2 * s ^ 6) ≤ (1 - c) * q := by
    calc
      _ ≤ (1 - c ^ 3) * (q / 3) := mul_le_mul_of_nonneg_left
        (by linarith only [he, hs]) (sub_nonneg.mpr (pow_le_one₀ hc.le hc'))
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₁ hq]
  have h₃ : (1 - c) * q ≤ (1 / c - 1) * q := by
    apply mul_le_mul_of_nonneg_right _ hq
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    nlinarith [sq_nonneg (1 - c)]
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₃) hb.le
  have h₅ := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hc.le hc' : c ^ 2 ≤ 1))
    (show 0 ≤ b ^ 2 * s ^ 4 by positivity)
  have hi :
      (1 - b / c) * q - b / c * (1 - b / c) * ((c * s) ^ 2) ^ 2 +
          2 / 3 * (b / c) ^ 3 * ((c * s) ^ 2) ^ 3 =
        q - b * (1 / c) * q - b * c ^ 3 * s ^ 4 + b ^ 2 * c ^ 2 * s ^ 4 +
          2 / 3 * b ^ 3 * c ^ 3 * s ^ 6 := by
    field_simp
    ring
  rw [hi]
  linarith only [h₄, h₅, congrArg (fun v : ℝ => b * v) he]

/-- Choosing the damping according to the actual distance gives the same
estimate as the extremal radius. Capping at a full step handles tiny distances. -/
theorem Comparison.damped (h : Comparison q u r)
    (hu : 0 ≤ u) (hs : 0 < s) (hbound : u ≤ s ^ 2)
    (hb : 0 < b) (hb' : b ≤ 1)
    (hq : s ^ 4 ≤ q) (he : 2 * b ^ 2 * s ^ 6 = q + s ^ 4) :
    r ≤ q - 2 / 3 * b * (q + s ^ 4) + b ^ 2 * s ^ 4 := by
  by_cases hsmall : u ≤ (b * s) ^ 2
  · have hi := polynomial hb hb' hb hq he
    rw [div_self hb.ne'] at hi
    refine (h.full.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu hsmall 3) (by norm_num))).trans ?_
    simpa using hi
  · let c := Real.sqrt u / s
    have hc : b ≤ c := (le_div_iff₀ hs).mpr
      ((Real.le_sqrt (by positivity) hu).mpr (le_of_not_ge hsmall))
    have hc' : c ≤ 1 := (div_le_iff₀ hs).mpr (by
      simpa using (Real.sqrt_le_iff.mpr ⟨hs.le, hbound⟩))
    have hcp := hb.trans_le hc
    have hcu : u = (c * s) ^ 2 := by
      rw [show c * s = Real.sqrt u by exact div_mul_cancel₀ _ hs.ne', Real.sq_sqrt hu]
    have ht := h (b / c) ⟨by positivity, (div_le_one hcp).mpr hc⟩
    rw [hcu] at ht
    exact ht.trans (polynomial hcp hc' hb hq he)

end CubicComparison
