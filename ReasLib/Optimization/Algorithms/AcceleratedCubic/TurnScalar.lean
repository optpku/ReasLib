/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trial lengths controlled by consecutive radial dual vectors
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Turn

variable {r q d e : ℝ}

/-- Auxiliary polynomial after squaring at the endpoint e = 0.043 r q. -/
private def P (r q : ℝ) :=
  0.774*q^5 - 0.790641*r*q^4 - 6*r^2*q^3 + 9.258*r^3*q^2 - r^5

private theorem fifth (hr : 0 ≤ r) (hrq : r ≤ q) : 0 ≤ P r q := by
  rcases le_total r (0.512*q) with h|h
  · let u := q-r/0.512
    let v := r/0.512
    have hu : 0 ≤ u := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hv : 0 ≤ v := by unfold v; positivity
    have hp : P (0.512*v) (u+v) = 0.774*u^5 + 3.465191808*u^4*v + 4.547903232*u^3*v^2 +
        1.835146573824*u^2*v^3 + 0.017350683648*u*v^4 + 0.003731161735168*v^5 := by
      unfold P
      ring
    rw [show 0.512*v = r by unfold v; ring, show u+v=q by unfold u v; ring] at hp
    rw [hp]
    positivity
  let u := (q-r)/0.488
  let v := (r-0.512*q)/0.488
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hrq) (by norm_num)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr h) (by norm_num)
  have hp : P (0.512*u+v) (u+v) = 0.003731161735168*u^5 + 0.019899755968*u^4*v +
      1.680268205824*u^3*v^2 + 5.729980688*u^2*v^3 + 6.334915808*u*v^4 + 2.241359*v^5 := by
    unfold P
    ring
  rw [show 0.512*u+v = r by unfold u v; ring, show u+v=q by unfold u v; ring] at hp
  rw [hp]
  positivity

/-- The choice of trial length q when d is larger than both squared radii. -/
private theorem angle_case (hr : 0 ≤ r) (hrq : r ≤ q) (hd : q^2 ≤ d)
    (hc : 0.043*r*q ≤ e) (he : d^2 = r^4+q^4-2*r*q*e) :
    r^3+2*q^3-3*q*e ≤ 3*q*d-q^3 := by
  have hq := hr.trans hrq
  rcases le_total (r^3) (3*q*e) with h|h
  · linarith only [h,mul_le_mul_of_nonneg_left hd hq]
  have hn : 0 ≤ d := (sq_nonneg q).trans hd
  have hm : 0 ≤ 6*q*r^3+18*q^4-18*r*q^3-9*q^2*(e+0.043*r*q) := by
    linarith only [mul_le_mul_of_nonneg_left h hq,
      mul_le_mul_of_nonneg_left hc (sq_nonneg q),
      mul_le_mul_of_nonneg_right hrq (pow_nonneg hq 3)]
  have h' : r^3+3*q^3-3*q*e ≤ 3*q*d := by
    apply le_of_sq_le_sq _ (by positivity)
    have h₁ := mul_nonneg hr (fifth hr hrq)
    unfold P at h₁
    linarith only [h₁,mul_nonneg (sub_nonneg.mpr hc) hm,congrArg (· * q^2) he]
  linarith only [h']

private theorem small_change (hr : 0 ≤ r) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (he : d^2 = r^4+q^4-2*r*q*e) (hh : 9*d ≤ 16*r^2) :
    r^3+2*q^3-3*q*e ≤ 3*Real.sqrt d*d-(Real.sqrt d)^3 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    have hd' : d = 0 := by linarith
    have hq' : q = 0 := by
      by_contra hn
      linarith only [he,congrArg (· ^ 2) hd',pow_pos (lt_of_le_of_ne hq (Ne.symm hn)) 4]
    simp [hq',hd']
  have hs : 3*Real.sqrt d ≤ 4*r := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hh,Real.sq_sqrt hd]
  have h₁ : 0 ≤ (r-q)^2*(r^2+2*r*q+3*q^2) := by positivity
  have h₂ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ Real.sqrt d*d by positivity)
  rw [mul_assoc,← mul_assoc (Real.sqrt d),← sq,Real.sq_sqrt hd] at h₂
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [he,h₁,h₂,congrArg (· * (r * Real.sqrt d)) (Real.sq_sqrt hd)]

private theorem within_new (hr : 0 ≤ r) (hq : 0 ≤ q) (hc : |e| ≤ r*q)
    (hd : 0 ≤ d) (he : d^2 = r^4+q^4-2*r*q*e) (hh : d ≤ q^2) :
    r^3+2*q^3-3*q*e ≤ 3*Real.sqrt d*d-(Real.sqrt d)^3 := by
  rcases hq.eq_or_lt with h|h
  · subst q
    exact small_change hr le_rfl hd he (by linarith [sq_nonneg r])
  have hx : q*(r^3+2*q^3-3*q*e) ≤ 2*d^2 := by
    rcases le_total (4*r) (3*q) with ha|ha
    · rcases hr.eq_or_lt with h'|h'
      · subst r; simp only [zero_mul] at hc
        have he' : e = 0 := abs_nonpos_iff.mp hc
        rw [he']
        linarith only [he]
      have hi : r^3 ≤ 2*q*e := by
        apply (mul_le_mul_iff_right₀ h').mp
        linarith only [he,pow_le_pow_left₀ hd hh 2]
      linarith only [he,mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr ha),
        mul_nonneg hq (pow_nonneg hr 3)]
    have h₁ : 0 ≤ r*(q-r)^2*(2*r+3*q) := by positivity
    linarith only [he,h₁,mul_le_mul_of_nonneg_left (abs_le.mp hc).2 (mul_nonneg hq (sub_nonneg.mpr ha))]
  have hs := Real.sqrt_le_iff.mpr ⟨hq,hh⟩
  apply (mul_le_mul_iff_right₀ h).mp
  have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.sqrt d*d by positivity)
  rw [← mul_assoc,← sq,Real.sq_sqrt hd] at h₁
  linarith only [hx,h₁,congrArg (· * (q * Real.sqrt d)) (Real.sq_sqrt hd)]

theorem scalar (hr : 0 ≤ r) (hq : 0 ≤ q) (hd : 0 ≤ d) (hc : |e| ≤ r*q)
    (he : d^2 = r^4+q^4-2*r*q*e)
    (h : 9*d ≤ 16*r^2 ∨ d ≤ q^2 ∨ 0.043*r*q ≤ e) :
    ∃ t : ℝ, 0 ≤ t ∧ r^3+2*q^3-3*q*e ≤ 3*t*d-t^3 := by
  rcases le_or_gt (9*d) (16*r^2) with hs|hs
  · exact ⟨_,Real.sqrt_nonneg _,small_change hr hq hd he hs⟩
  rcases le_or_gt d (q^2) with hn|hn
  · exact ⟨_,Real.sqrt_nonneg _,within_new hr hq hc hd he hn⟩
  have ha := (h.resolve_left hs.not_ge).resolve_left hn.not_ge
  have hp : 0 ≤ e := le_trans (by positivity) ha
  have hrq : r ≤ q := by
    by_contra! h'
    have hl : 0 < r := hq.trans_lt h'
    linarith only [he,pow_le_pow_left₀ hq h'.le 4,
      pow_le_pow_left₀ (by positivity) hs.le 2,pow_pos hl 4,
      show 0 ≤ r*q*e by positivity]
  exact ⟨q,hq,angle_case hr hrq hn.le ha he⟩

end AcceleratedCubic.Turn
