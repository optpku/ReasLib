/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Scalar inequalities for the universal barrier

The rough third-moment constant suffices for a single absolute scaling in
every dimension. No attempt is made to optimize the numerical constants.
-/

public section

namespace PolarVolume

private theorem scaled_cubic {N m s w : ℝ} (hN : 1 ≤ N) (hs : 0 ≤ s)
    (hw : |w| ≤ 27648*s^3) :
    |N*(N+1)*(N+2)*w + 6*N*(N+1)*m*s^2 + 2*N*m^3| ≤
      200000 * Real.sqrt (N*(N+1)*s^2 + N*m^2) ^ 3 := by
  have hn : 0 < N := by linarith
  let r := Real.sqrt (N*(N+1)*s^2 + N*m^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = N*(N+1)*s^2 + N*m^2 := Real.sq_sqrt (by positivity)
  have h1 : N*(N+1)*s^2 ≤ r^2 := he.symm ▸ le_add_of_nonneg_right (by positivity)
  have h2 : N*m^2 ≤ r^2 := he.symm ▸ le_add_of_nonneg_left (by positivity)
  have hm : |m| ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) hN).trans h2
  have ht : N*s ≤ r := by
    apply le_of_sq_le_sq _ hr
    rw [mul_pow, pow_two N]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show N ≤ N+1 by linarith) hn.le) (sq_nonneg _)) h1
  have hw' : |N*(N+1)*(N+2)*w| ≤ 165888*r^3 := by
    rw [abs_mul, abs_of_pos (show 0 < N*(N+1)*(N+2) by positivity)]
    calc
      _ ≤ N*(2*N)*(3*N)*(27648*s^3) := by gcongr <;> linarith
      _ = 165888*(N*s)^3 := by ring
      _ ≤ 165888*r^3 := by gcongr
  have hb : |6*N*(N+1)*m*s^2| ≤ 6*r^3 := by
    rw [show 6*N*(N+1)*m*s^2 = 6*(N*(N+1)*s^2)*m by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 6*(N*(N+1)*s^2))]
    exact le_trans (show _ ≤ 6*r^2*r by gcongr) (by exact le_of_eq (by ring))
  have hc : |2*N*m^3| ≤ 2*r^3 := by
    rw [show 2*N*m^3 = 2*(N*m^2)*m by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2*(N*m^2))]
    exact le_trans (show _ ≤ 2*r^2*r by gcongr) (by exact le_of_eq (by ring))
  change _ ≤ 200000 * r^3
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith only [hw',hb,hc,pow_nonneg hr 3]

/-- The scaled second derivative is nonnegative, the cubic bound has coefficient two
and the gradient inequality has parameter at most twice the scale times the dimension. -/
theorem scaled_estimates {d m s w : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s)
    (hw : |w| ≤ 27648*s^3) :
    let a : ℝ := 100000 ^ 2
    let N := d + 1
    let g := a * (N*m)
    let H := a * (N*(N+1)*s^2 + N*m^2)
    let T := a * (N*(N+1)*(N+2)*w + 6*N*(N+1)*m*s^2 + 2*N*m^3)
    0 ≤ H ∧ |T| ≤ 2 * Real.sqrt H ^ 3 ∧ 2*g - H ≤ (2*a)*d := by
  have hN : 1 ≤ d+1 := by linarith
  have hn : 0 < d+1 := by linarith
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : 0 < (100000:ℝ)^2),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    refine (mul_le_mul_of_nonneg_left (scaled_cubic (m := m) hN hs hw) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  · have h := mul_nonneg hn.le (sq_nonneg (m-1))
    have ht : 0 ≤ (d+1)*(d+1+1)*s^2 := by positivity
    linarith only [h,ht,hd]

end PolarVolume
