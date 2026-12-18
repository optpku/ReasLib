/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.CubicGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal comparisons under a bound on the cubed radius

Nonnegative objective error constrains both the radius and the distance to
the comparator. This permits a larger weight on the last trial.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic

private theorem chord {β K r d R : ℝ} (hb : 0 ≤ β)
    (hd : d ≤ K*R) (hl : r ≤ R+d) (hr : R ≤ r) (ha : β*(K*R) ≤ r) :
    β*d^3 - 3/2*r*d^2 ≤ β*(r-R)^3 - 3/2*r*(r-R)^2 := by
  have h : 0 ≤ d-(r-R) := by linarith
  have hj : 0 ≤ (d-(r-R))^2 * (d+2*(r-R)) := by
    have := sub_nonneg.mpr hr
    have hd' : 0 ≤ d := by linarith
    positivity
  have hk := mul_le_mul_of_nonneg_right
    (show β*d ≤ r from (mul_le_mul_of_nonneg_left hd hb).trans ha)
    (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hr) (by linarith : r-R ≤ d) 2))
  linarith only [hk,mul_nonneg hb hj]

private theorem small_cap {r d R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hu : d ≤ r+R)
    (he : 0 ≤ R^3/12 - 0.306*r^3 + 3/2*r*(R^2-d^2)) :
    d ≤ 1.18*R := by
  by_contra! h
  have hi : 0.18*R < r := by linarith only [h,hu]
  have hj := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)) (show 0 < r by linarith)
  linarith only [he, hj, mul_le_mul_of_nonneg_right hi.le (sq_nonneg R),
    pow_nonneg hr 3,pow_nonneg hR 3]

private theorem long_cap {r d R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) (hu : d ≤ r+R)
    (hl : r ≤ R+d) (he : 0 ≤ R^3/12 + 0.115*r^3 + 3/2*r*(R^2-d^2)) :
    d ≤ 1.31*R := by
  have hc : r ≤ 2.25*R := by
    by_contra! h
    have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ r-R by linarith) (show r-R ≤ d by linarith) 2) hr
    have hp : 0 < r := by linarith
    linarith only [he,hj,mul_lt_mul_of_pos_right h (sq_pos_of_pos hp),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h.le 2) hR,
      pow_nonneg hR 3]
  by_contra! h
  have hi : 0.31*R < r := by linarith only [h,hu]
  have hj := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)) (show 0 < r by linarith)
  linarith only [he,hj,mul_le_mul_of_nonneg_right hi.le (sq_nonneg R),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hc 2) hr,pow_nonneg hR 3]

/-- Terminal scalar comparison for the numerator eight. -/
theorem terminal_short {r d R e : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hu : d ≤ r+R) (hl : r ≤ R+d) (hp : 0 ≤ e)
    (he : e ≤ R^3/12 - 0.306*r^3 + 3/2*r*(R^2-d^2)) :
    e + 0.692*d^3 ≤ 4/3*R^3 := by
  have hc := small_cap hr hR hu (hp.trans he)
  rcases le_total (0.692*d) (3/2*r) with h|h
  · rcases le_total r R with h'|h'
    · have hi : 0 ≤ (r-R)^2 * (r+2*R) := by positivity
      linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg d),hi,
        mul_le_mul_of_nonneg_right h' (sq_nonneg R),pow_nonneg hR 3]
    have hi := chord (by norm_num : (0:ℝ) ≤ 0.692) hc hl h' (by linarith)
    linarith only [he,hi,pow_nonneg (sub_nonneg.mpr h') 3,
      mul_nonneg hR (sq_nonneg (r-1.125*R)),pow_nonneg hR 3,
      mul_nonneg (sub_nonneg.mpr h') (sq_nonneg R)]
  · have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hc 2) (sub_nonneg.mpr h)
    linarith only [he,hi,mul_le_mul_of_nonneg_right hc (sq_nonneg R),
      mul_nonneg hr (sq_nonneg R),pow_nonneg hr 3,pow_nonneg hR 3]

/-- Larger allowed radius coefficient when the numerator is fourteen. -/
theorem terminal_long {r d R e : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hu : d ≤ r+R) (hl : r ≤ R+d) (hp : 0 ≤ e)
    (he : e ≤ R^3/12 + 0.115*r^3 + 3/2*r*(R^2-d^2)) :
    e + 0.821*d^3 ≤ 7/3*R^3 := by
  have hc := long_cap hr hR hu hl (hp.trans he)
  rcases le_total (0.821*d) (3/2*r) with h|h
  · rcases le_total r (1.1*R) with h'|h'
    · linarith only [he,mul_le_mul_of_nonneg_right h (sq_nonneg d),
        pow_le_pow_left₀ hr h' 3,mul_le_mul_of_nonneg_right h' (sq_nonneg R),pow_nonneg hR 3]
    have h₀ : R ≤ r := by linarith
    have hi := chord (by norm_num : (0:ℝ) ≤ 0.821) hc hl h₀ (by linarith)
    have hj : 0 ≤ (r-1.55*R)^2 * (r+0.1*R) := by positivity
    linarith only [he,hi,hj,mul_nonneg hR (sq_nonneg (r-1.58*R)),pow_nonneg hR 3,
      mul_nonneg (sub_nonneg.mpr h₀) (sq_nonneg R)]
  · have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hc 2) (sub_nonneg.mpr h)
    have hj : r ≤ 1.1*R := by linarith
    linarith only [he,hi,mul_le_mul_of_nonneg_right hc (sq_nonneg R),
      mul_nonneg hr (sq_nonneg R),pow_le_pow_left₀ hr hj 3,pow_nonneg hR 3]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Apply the last numerical test to an estimate in an inner product space. -/
theorem terminal_comparison {L a b β γ c X Y : ℝ} {o v z : E}
    (hl : 0 < L) (hp : 0 ≤ X) (ha : a ≤ b) (hb : β ≤ γ)
    (he : X + L * CubicGrowth.remainderAt o v z ≤
      13/12*L*‖z-o‖^3 + L*a*‖v-o‖^3)
    (ht : Y ≤ X + L*β*‖z-v‖^3)
    (hc : ∀ {r d R e : ℝ}, 0 ≤ r → 0 ≤ d → 0 ≤ R → d ≤ r+R → r ≤ R+d → 0 ≤ e →
      e ≤ R^3/12 + (b-1/2)*r^3 + 3/2*r*(R^2-d^2) → e+γ*d^3 ≤ c*R^3) :
    Y ≤ c*L*‖z-o‖^3 := by
  have hu : ‖z-v‖ ≤ ‖v-o‖+‖z-o‖ := by
    simpa [norm_sub_rev o v, add_comm] using norm_sub_le_norm_sub_add_norm_sub z o v
  have hd : ‖v-o‖ ≤ ‖z-o‖+‖z-v‖ := by
    simpa [norm_sub_rev v z, add_comm] using norm_sub_le_norm_sub_add_norm_sub v z o
  have hi : 2 * inner ℝ (v-o) (z-v) = ‖z-o‖^2 - ‖v-o‖^2 - ‖z-v‖^2 := by
    have hn := norm_add_sq_real (v-o) (z-v)
    rw [add_comm (v-o), sub_add_sub_cancel] at hn
    linarith only [hn]
  have h := hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu hd (div_nonneg hp hl.le)
  have hj : X/L+γ*‖z-v‖^3 ≤ c*‖z-o‖^3 := by
    apply h
    apply (div_le_iff₀ hl).mpr
    unfold CubicGrowth.remainderAt at he
    linarith only [he,congrArg (· * (L*‖v-o‖)) hi,
      mul_le_mul_of_nonneg_right ha (show 0 ≤ L*‖v-o‖^3 by positivity)]
  rw [add_comm,← le_sub_iff_add_le',div_le_iff₀ hl] at hj
  linarith only [hj, ht, mul_le_mul_of_nonneg_right hb
    (show 0 ≤ L*‖z-v‖^3 by positivity)]

end AcceleratedCubic
