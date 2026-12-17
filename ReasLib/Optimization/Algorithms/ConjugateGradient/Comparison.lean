/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Quadratic
public import Mathlib.Tactic.GCongr

/-! # Uniform estimates for the scaled coefficients in conjugate gradients -/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Estimate a coefficient difference at the scale of its underlying vectors.
The estimate still applies when one or both denominators vanish. -/
theorem scaled_diff_le {a b p r s t m K A B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 < m)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : m * a ^ 2 ≤ p) (hr : m * b ^ 2 ≤ r)
    (hs : |s| ≤ K) (ht : |t| ≤ K)
    (hn : |p * s - r * t| ≤ A * (a + b)) (hd : |p - r| ≤ B * (a + b)) :
    |s - t| * a ≤ 4 * (A + K * B) / m := by
  have hk : 0 ≤ K := (abs_nonneg _).trans hs
  have hleft : p * |s - t| ≤ (A + K * B) * (a + b) := by
    calc
      _ = |(p * s - r * t) - t * (p - r)| := by
        rw [show p * s - r * t - t * (p - r) = p * (s - t) by ring, abs_mul,
          abs_of_nonneg (show 0 ≤ p from (by positivity : 0 ≤ m * a ^ 2).trans hp)]
      _ ≤ |p * s - r * t| + |t * (p - r)| := abs_sub _ _
      _ ≤ A * (a + b) + K * (B * (a + b)) := by
        rw [abs_mul]
        exact add_le_add hn (mul_le_mul ht hd (abs_nonneg _) hk)
      _ = _ := by ring
  have hright : r * |s - t| ≤ (A + K * B) * (a + b) := by
    calc
      _ = |(p * s - r * t) - s * (p - r)| := by
        rw [show p * s - r * t - s * (p - r) = r * (s - t) by ring, abs_mul,
          abs_of_nonneg (show 0 ≤ r from (by positivity : 0 ≤ m * b ^ 2).trans hr)]
      _ ≤ |p * s - r * t| + |s * (p - r)| := abs_sub _ _
      _ ≤ A * (a + b) + K * (B * (a + b)) := by
        rw [abs_mul]
        exact add_le_add hn (mul_le_mul hs hd (abs_nonneg _) hk)
      _ = _ := by ring
  have hsum : m * (a + b) ^ 2 ≤ 2 * (p + r) := by
    nlinarith [mul_nonneg hm.le (sq_nonneg (a - b))]
  rcases (add_nonneg ha hb).eq_or_lt with he | hl
  · have h0 : a = 0 := by linarith
    rw [h0, mul_zero]
    positivity
  refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) (abs_nonneg _)) ?_
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ hl
  calc
    _ = m * (a + b) ^ 2 * |s - t| := by ring
    _ ≤ 2 * (p + r) * |s - t| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    _ ≤ _ := by linarith

theorem inner_diff_le (x y u v : E) :
    |⟪x, y⟫ - ⟪u, v⟫| ≤ ‖x - u‖ * ‖y‖ + ‖u‖ * ‖y - v‖ := by
  rw [show ⟪x, y⟫ - ⟪u, v⟫ = ⟪x - u, y⟫ + ⟪u, y - v⟫ by
    rw [inner_sub_left, inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))

omit [InnerProductSpace ℝ E] in
theorem sq_diff_le (x y : E) : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) by ring, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

theorem curvature_diff_le (H : E →L[ℝ] E) (d D : E) :
    |⟪H d, d⟫ - ⟪H D, D⟫| ≤ ‖H‖ * ‖d - D‖ * (‖d‖ + ‖D‖) := by
  refine (inner_diff_le (H d) d (H D) D).trans ?_
  rw [← map_sub]
  calc
    _ ≤ ‖H‖ * ‖d - D‖ * ‖d‖ + ‖H‖ * ‖D‖ * ‖d - D‖ := by
      gcongr <;> exact H.le_opNorm _
    _ = _ := by ring

theorem smul_diff_le (s t : ℝ) (x y : E) :
    ‖s • x - t • y‖ ≤ |s - t| * ‖x‖ + |t| * ‖x - y‖ := by
  rw [show s • x - t • y = (s - t) • x + t • (x - y) by
    rw [sub_smul, smul_sub]; abel]
  simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le ((s - t) • x) (t • (x - y))

end NonlinearCG

end
