/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy after a change of direction on a line

All errors are divided by the positive Hessian Lipschitz constant.
The point R is a minimizer. The signed positions r and q describe the
old and new estimating minimizers relative to the initial point. The
letter Z denotes the new supporting plane evaluated at the old iterate.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

open RadialStep (weight)

variable {j : ℕ} {R X Y Z x y r q : ℝ}

def force (r q : ℝ) := 3*(r^2 - |q| * q)

structure Step (j : ℕ) (R X Y Z x y r q : ℝ) : Prop where
  nonneg : 0 ≤ Y
  support : Z ≤ X
  prior : (total (j+1)-total j)*Z ≤ force r q * (x-R)
  current : (total (j+1)-total j)*Y ≤ force r q * (y-R)
  direction : force r q * (total (j+1)*y - total j*x - (total (j+1)-total j)*r) ≤ 0
  trial : ∀ t : ℝ, total (j+1)*Y ≤ total j*Z + force r q*(t-R) + weight j*|t-r|^3

def Full (j : ℕ) (R X r : ℝ) := total j*X + 2*r^3 ≤ 3*r^2*R

def Early (j : ℕ) (R X x r : ℝ) :=
  0 ≤ x ∧ x ≤ R ∧ (total j-1)*X + 2*r^3 + r^3 / total j ≤ 3*r^2*R

def Safe (j : ℕ) (R X x r : ℝ) := 0 ≤ r ∧ (Full j R X r ∨ Early j R X x r)

theorem Safe.bound (h : Safe j R X x r) (hj : 2 ≤ j) (hR : 0 ≤ R) :
    total j * X ≤ 4/3 * R^3 := by
  have hr := h.1
  have h₀ := mul_nonneg (sq_nonneg (R-r)) (show 0 ≤ R+2*r by positivity)
  have ht : 4 ≤ total j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact next_floor (by omega)
  rcases h.2 with h|⟨_,_,h⟩
  · unfold Full at h
    linarith only [h,h₀,pow_nonneg hR 3]
  have hp := div_nonneg (pow_nonneg hr 3) (show 0 ≤ total j by linarith)
  have hx : (total j - 1)*X ≤ R^3 := by linarith only [h,hp,h₀]
  apply (mul_le_mul_iff_right₀ (show 0 < total j-1 by linarith)).mp
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ total j by linarith),
    mul_le_mul_of_nonneg_right ht (pow_nonneg hR 3)]

namespace Step

variable (h : Step j R X Y Z x y r q)

include h

/-- The test t = 0 excludes a negative new position. If the old radius
is zero, the test t = q excludes it even when R is also zero. -/
theorem close (hj : 1 ≤ j) (hR : 0 ≤ R) (hr : 0 ≤ r) (hc : Full j R Z r) :
    0 ≤ q ∧ Full (j+1) R Y q := by
  have hp := zero_lt_one.trans_le (total_one hj)
  have hb := mul_nonneg (hp.trans (total_growth j)).le h.nonneg
  have hl := (weight_bounds j).2
  have hq : 0 ≤ q := by
    by_contra! hq
    have ht := h.trial 0
    rw [force, abs_of_neg hq, zero_sub r, abs_neg, abs_of_nonneg hr] at ht
    unfold Full at hc
    have hm := mul_le_mul_of_nonneg_right hl (pow_nonneg hr 3)
    have hx := mul_nonneg (sq_nonneg q) hR
    have hz : r = 0 := by
      by_contra hn
      linarith only [ht,hc,hm,hx,hb,pow_pos (lt_of_le_of_ne hr (Ne.symm hn)) 3]
    have ht' := h.trial q
    rw [force, hz, sub_zero, abs_of_neg hq] at ht'
    rw [hz] at hc
    linarith only [ht',hc,hb,hx,pow_pos (neg_pos.mpr hq) 3,
      mul_le_mul_of_nonneg_right hl (pow_nonneg (neg_pos.mpr hq).le 3)]
  refine ⟨hq, ?_⟩
  have ht := h.trial q
  rw [force, abs_of_nonneg hq] at ht
  have hv := mul_le_mul_of_nonneg_right hl (pow_nonneg (abs_nonneg (q-r)) 3)
  unfold Full at hc ⊢
  rcases le_total r q with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')] at ht hv
    linarith only [ht,hv,hc,mul_nonneg hr (sq_nonneg (q-r))]
  rw [abs_of_nonpos (sub_nonpos.mpr h')] at ht hv
  linarith only [ht,hv,hc,mul_nonneg (show 0 ≤ r+2*q by positivity) (sq_nonneg (q-r))]

end Step

end AcceleratedCubic.Line
