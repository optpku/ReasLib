/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound for two successive radii

The proof uses a disk constraint and two scalar endpoint estimates.
The secant between the endpoints also bounds the cubic term.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

/-- Relations between two radii and the change of the dual vector.
Here l is the distance, b the absolute difference of the radii, t the
square root of the dual distance and K the dual pairing. -/
structure Shape (t l b K D : ℝ) : Prop where
  ht : 0 ≤ t
  hl : 0 ≤ l
  hb : 0 ≤ b
  bl : b ≤ l
  disk : l^2 + b^2 ≤ 2*t^2
  lower : 2*t*l^2 ≤ 3*K
  upper : K ≤ l*t^2
  pos : 0 ≤ D
  rem : D ≤ 3/2*K + b/4*(3*l^2-b^2)

variable {t l b K D c e a : ℝ}

namespace Shape

variable (h : Shape t l b K D)

include h

private theorem small_disk :
    0.8*(3/2*(l*t^2) + b/4*(3*l^2-b^2)) + 0.24*t^3 +
      34/75 * t*(l-0.816*t)^2 ≤ 2.448*t^3 := by
  have ht := h.ht
  have hb := h.hb
  have h₁ := mul_le_mul_of_nonneg_right h.disk
    (show 0 ≤ 1879 / 3000 * t + 0.6 * b by positivity)
  have h₂ : 0 ≤ 0.173*t*(l-(1438/3125)/(2*0.173)*t)^2 := by positivity
  have h₃ : 0 ≤ (b-0.493*t)^2*(0.8*(b+2*0.493*t)+1879/3000*t) := by positivity
  linarith only [h₁,h₂,h₃,mul_nonneg hb (sq_nonneg t),pow_nonneg ht 3]

private def charge (t l K c : ℝ) :=
  (5/9:ℝ)*c*(t*l^2+c^2*t^3-2*c*K)

private theorem small :
    0.8*D + 0.24*t^3 + charge t l K 0.816 ≤ 2.448*t^3 := by
  unfold charge
  linarith only [h.rem,h.upper,h.small_disk]

private theorem ceiling : D ≤ 2.76*t^3 := by
  linarith only [h.rem,h.upper,h.small_disk,
    mul_nonneg h.ht (sq_nonneg (l-0.816*t))]

private theorem big :
    1.01*D + 0.24*t^3 + charge t l K (4/3) ≤ 4*t^3 := by
  have ht := h.ht
  have hl := h.hl
  have hb := h.hb
  unfold charge
  rcases le_total l t with hh|hh
  · have hq : b*(3*l^2-b^2) ≤ 2*l^3 := by
      linarith only [mul_nonneg (sq_nonneg (l-b)) (show 0 ≤ 2*l+b by positivity)]
    linarith only [h.lower,h.rem,h.upper,hq,pow_le_pow_left₀ hl hh 3,
      mul_le_mul_of_nonneg_right hh (sq_nonneg t),mul_nonneg ht (sq_nonneg l),pow_nonneg ht 3]
  linarith only [h.lower,h.ceiling,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hh 2) ht,
    pow_nonneg ht 3]

private theorem secant (hl : 0.816 ≤ c) (hu : c ≤ 4/3) :
    (0.8+0.4*(c-0.816))*D + 0.24*t^3 + charge t l K c ≤ 3*c*t^3 := by
  have ht := h.ht
  have ha : l ≤ 1.42*t := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h.disk,sq_nonneg b,sq_nonneg t]
  have hk : 2*K ≤ (0.816+c+4/3)*t^3 := by
    linarith only [h.upper,mul_le_mul_of_nonneg_right ha (sq_nonneg t),
      mul_le_mul_of_nonneg_right hl (pow_nonneg ht 3),pow_nonneg ht 3]
  have h₁ := mul_le_mul_of_nonneg_right h.small (sub_nonneg.mpr hu)
  have h₂ := mul_le_mul_of_nonneg_right h.big (sub_nonneg.mpr hl)
  have h₃ := mul_le_mul_of_nonneg_left hk
    (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
  unfold charge at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,mul_nonneg (sub_nonneg.mpr hl) h.pos]

/-- An allowance for the preceding displacement fits inside the
one-step decrease, uniformly in the index and the angle. -/
theorem budget (hl : 0.816 ≤ c) (hu : c ≤ 4/3)
    (ha : a ≤ 0.8+0.4*(c-0.816)) (hz : t = 0 → e = 0)
    (hid : t*e^2 = t*l^2+c^2*t^3-2*c*K) :
    a*D + 0.24*t^3 + 5/9*e^3 ≤ 3*c*t^3 := by
  have ht := h.ht
  have hk : 0 ≤ K := by linarith only [h.lower,mul_nonneg ht (sq_nonneg l)]
  have hc : 0 ≤ c := by linarith
  have hes : e ≤ c*t := by
    rcases ht.eq_or_lt with h₀|h₀
    · rw [hz h₀.symm, ← h₀, mul_zero]
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_right₀ h₀).mp
    linarith only [hid,h.lower,hk,mul_le_mul_of_nonneg_right hl hk]
  have hs := h.secant hl hu
  unfold charge at hs
  rw [← hid] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right ha h.pos,
    mul_le_mul_of_nonneg_right hes (sq_nonneg e)]

end Shape

end AcceleratedCubic.Consecutive
