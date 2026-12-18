/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.TwoRadii
public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial geometry and the discrepancy left by a quadratic step
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace
open CubicGrowth

private theorem disk {a b l t K : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ l) (ha : l ≤ a)
    (h : t^2 ≤ (a^2+b^2)/2)
    (hk : 2*K = a*(l^2+b^2)) :
    2*t*l^2 ≤ 3*K := by
  have hn := hl.trans ha
  have aux : t^2*l^2 ≤ a*K := by
    linarith only [congrArg (a * ·) hk,mul_le_mul_of_nonneg_right h (sq_nonneg l),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl ha 2) (sq_nonneg b)]
  rcases le_total t (0.75*a) with h'|h'
  · linarith only [hk,mul_le_mul_of_nonneg_right h' (sq_nonneg l),mul_nonneg hn (sq_nonneg b)]
  rcases ht.eq_or_lt with he|he
  · rw [← he]
    linarith only [hk,mul_nonneg hn (add_nonneg (sq_nonneg l) (sq_nonneg b))]
  have hp : 0 ≤ K := by linarith only [hk,mul_nonneg hn (add_nonneg (sq_nonneg l) (sq_nonneg b))]
  apply (mul_le_mul_iff_right₀ he).mp
  linarith only [aux,mul_le_mul_of_nonneg_right h' hp,mul_nonneg hn hp]

theorem remainder_nn (o v w : E) : 0 ≤ remainderAt o v w :=
  (mul_nonneg modulus_pos.le (pow_nonneg (norm_nonneg _) 3)).trans (modulus_lower o v w)

/-- The pairing contains more information than a lower bound
on the cubic remainder alone. -/
theorem radius_shape (o v w : E) {t : ℝ} (ht : 0 ≤ t)
    (hd : ‖momentum o v - momentum o w‖ = t^2) :
    Shape t ‖v-w‖ |‖w-o‖ - ‖v-o‖| ⟪momentum o v - momentum o w,v-w⟫
      (remainderAt o w v) := by
  let r := ‖v-o‖
  let q := ‖w-o‖
  let a := q+r
  let b := |q-r|
  let l := ‖v-w‖
  let u := momentum o v - momentum o w
  let K := ⟪u,v-w⟫
  have ha : l ≤ a := by
    unfold l a q r
    simpa [add_comm] using norm_sub_le (v-o) (w-o)
  have hb : b ≤ l := by
    unfold l b q r
    simpa only [sub_sub_sub_cancel_right,norm_sub_rev w v] using
      abs_norm_sub_norm_le (w-o) (v-o)
  have hl : 0 ≤ l := norm_nonneg _
  have hbs : b^2=(q-r)^2 := sq_abs _
  have hls : l^2=r^2+q^2-2*⟪v-o,w-o⟫ := by
    simpa only [sub_sub_sub_cancel_right, sub_add_eq_add_sub] using norm_sub_sq_real (v-o) (w-o)
  have hk : 2*K = a*(l^2+b^2) := by
    rw [hls,hbs]
    unfold a q r K u momentum
    rw [← sub_sub_sub_cancel_right v w o,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,inner_sub_right _ (v-o) (w-o),inner_sub_right _ (v-o) (w-o),real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (w-o) (v-o)]
    ring
  have hu : t^2 ≤ (a^2+b^2)/2 := by
    have he := norm_sub_le (momentum o v) (momentum o w)
    rw [hd,momentum,momentum,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _)] at he
    rw [hbs]
    unfold a q r
    linarith only [he]
  change Shape t l b K _
  refine ⟨ht,hl,abs_nonneg _,hb,?_,disk ht hl ha hu hk,?_,remainder_nn _ _ _,?_⟩
  · have hp := congrArg (· ^ 2) hd
    simp only [momentum, norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at hp
    have hsq : (l^2+b^2)^2 ≤ (2*t^2)^2 := by
      have hx : (l^2+b^2)^2 + (a^2-l^2)*(l^2+3*b^2) = (2*t^2)^2 := by
        rw [hls,hbs]
        unfold a r q
        linarith only [hp]
      linarith only [hx,mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hl ha 2))
        (show 0 ≤ l^2+3*b^2 by positivity)]
    exact le_of_sq_le_sq hsq (by positivity)
  · exact (real_inner_le_norm _ _).trans_eq (by rw [hd,mul_comm])
  · have he : remainderAt o w v = 3/2*K + (q-r)/4*(3*l^2-b^2) := by
      have hx : K = a*(l^2+b^2)/2 := by linarith only [hk]
      rw [hx,hls,hbs]
      unfold remainderAt a q r
      rw [← sub_sub_sub_cancel_right v w o,inner_sub_right,real_inner_self_eq_norm_sq,
        real_inner_comm (w-o) (v-o)]
      ring
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_abs_self (q-r)) (by norm_num))
      (by linarith only [pow_le_pow_left₀ (abs_nonneg (q-r)) hb 2,sq_nonneg l]))

variable {t c a : ℝ} {o v w d : E}

/-- The vector d is the scaled displacement from the interpolated
point. No direction has to be chosen for a zero displacement. -/
theorem allowance (ht : 0 ≤ t) (hd : ‖momentum o v - momentum o w‖ = t^2)
    (hl : 0.816 ≤ c) (hu : c ≤ 4/3) (ha : a ≤ 0.8+0.4*(c-0.816))
    (he : ‖d‖ = c*t) (hp : t • d = c • (momentum o v - momentum o w)) :
    a*remainderAt o w v + 0.24*t^3 + 5/9*‖v-d-w‖^3 ≤ 3*c*t^3 := by
  let u := momentum o v - momentum o w
  have h := radius_shape o v w ht hd
  have hg : t*⟪d,v-w⟫ = c*⟪u,v-w⟫ := by
    rw [← real_inner_smul_left, hp, real_inner_smul_left]
  apply h.budget hl hu ha
  · intro hz
    have hx := h.disk
    rw [hz] at hx he
    have hvw : v = w := sub_eq_zero.mp (norm_eq_zero.mp (by
      apply le_antisymm _ (norm_nonneg _)
      nlinarith [sq_nonneg |‖w-o‖ - ‖v-o‖|] : ‖v-w‖ = 0))
    rw [hvw,norm_eq_zero.mp (show ‖d‖ = 0 by rw [he,mul_zero]),sub_zero,sub_self,norm_zero]
  · rw [sub_right_comm,norm_sub_sq_real,he,real_inner_comm d (v-w)]
    unfold u at hg
    linarith only [hg]

/-- A sharp scalar Young inequality for the cross term. -/
theorem cross (h : ‖momentum o v - momentum o w‖ = t^2)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a ≤ 1/5) (d : E) :
    -(3*a*⟪momentum o v - momentum o w,d⟫) ≤ 0.24*t^3 + 5/9*‖d‖^3 := by
  have hv := (abs_le.mp (abs_real_inner_le_norm (momentum o v - momentum o w) d)).1
  rw [h] at hv
  have h₁ : 0 ≤ (‖d‖-0.6*t)^2 * (‖d‖ + 1.2*t) := by positivity
  linarith only [h₁,mul_le_mul_of_nonneg_left hv ha,
    mul_le_mul_of_nonneg_right ha' (mul_nonneg (sq_nonneg t) (norm_nonneg d))]

end AcceleratedCubic.Consecutive
