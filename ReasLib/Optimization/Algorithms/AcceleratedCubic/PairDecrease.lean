/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairWeights
public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The radial part of the two-step inequality
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace
open CubicGrowth

variable {j : ℕ} {o v w u : E}

private theorem radial (h : momentum o v - momentum o w = (delta j/3*‖u‖) • u) :
    ‖momentum o v - momentum o w‖ = (scale j*‖u‖)^2 ∧
    ‖ratio j • u‖ = speed j * (scale j*‖u‖) ∧
    (scale j*‖u‖) • ratio j • u = speed j • (momentum o v - momentum o w) ∧
    ⟪momentum o v - momentum o w,ratio j • u⟫ = speed j*(scale j*‖u‖)^3 := by
  have hd := delta_pos j
  rw [h,← scale_sq]
  have hp := ratio_pos j
  refine ⟨?_,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow]
    ring
  · rw [norm_smul,Real.norm_of_nonneg hp.le,← mul_assoc,rate]
  · rw [smul_smul,smul_smul,← rate j]
    congr 1
    ring
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,← rate j]
  ring

private theorem identity (o v w z : E) :
    remainderAt o w z - remainderAt o v z =
      remainderAt o w v + 3*⟪momentum o v - momentum o w,z-v⟫ :=
  remainder_sub o v w z

/-- Shift one fifth of the preceding linear pairing forward, weighted
by the ratio of consecutive increments. Its discrepancy is paid once. -/
theorem forward (hj : 1 ≤ j) (z p : E)
    (h : momentum o v - momentum o w = (delta j/3*‖u‖) • u) :
    (1-share j)*(remainderAt o w z - remainderAt o v z) +
      3*⟪momentum o v - momentum o w,v-ratio j • u-z⟫ + 5/9*‖v-ratio j • u-w‖^3 ≤
    3*share j*⟪momentum o v - momentum o w,p-z⟫ + 5/9*‖p-v‖^3 := by
  obtain ⟨hd,he,hp,hi⟩ := radial h
  obtain ⟨hl,hu,ha⟩ := speed_bounds j hj
  have ht := mul_nonneg (scale_pos j).le (norm_nonneg u)
  have hw := allowance ht hd hl hu ha he hp
  have hx := cross hd ht (share_bounds j).1 (share_bounds j).2 (p-v)
  rw [identity,inner_sub_right,inner_sub_right,inner_sub_right _ v _,hi,
    inner_sub_right _ p _]
  rw [inner_sub_right] at hx
  linarith only [hw,hx]

private theorem start_coeff : share 1 = 1/15 := by norm_num [share]

private theorem start_speed : speed 1 = 4/3 := by norm_num [speed,scale,ratio,delta]

private theorem start_gap {t : ℝ} (ht : 0 ≤ t) (hd : ‖momentum o o - momentum o w‖ = t^2)
    (he : ‖ratio 1 • u‖ = speed 1 * t)
    (hp : t • ratio 1 • u = speed 1 • (momentum o o - momentum o w)) :
    ‖o-ratio 1 • u-w‖ ≤ 4/3*t := by
  have h := radius_shape o o w ht hd
  rw [start_speed] at he hp
  have hx := congrArg (fun x => ⟪x,o-w⟫) hp
  simp only [real_inner_smul_left] at hx
  rcases ht.eq_or_lt with hz|hz
  · rw [← hz] at he ⊢
    have hs := h.disk
    rw [← hz] at hs
    have hvw : o = w := sub_eq_zero.mp (norm_eq_zero.mp (by
      apply le_antisymm _ (norm_nonneg _)
      nlinarith [sq_nonneg |‖w-o‖ - ‖o-o‖|]
         : ‖o-w‖ = 0))
    rw [norm_eq_zero.mp (show ‖ratio 1 • u‖ = 0 by rw [he,mul_zero]),sub_zero,hvw,sub_self,
      norm_zero,mul_zero]
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ hz).mp
  rw [sub_right_comm,norm_sub_sq_real,he,real_inner_comm (ratio 1 • u) (o-w),real_inner_smul_left]
  linarith only [hx,h.lower,mul_nonneg ht (sq_nonneg ‖o-w‖)]

/-- There is no preceding point at index one. The initial surcharge
is bounded directly by a small multiple of the cubed radius. -/
theorem first (z : E)
    (h : momentum o o - momentum o w = (delta 1/3*‖u‖) • u) :
    (1-share 1)*remainderAt o w z +
      3*⟪momentum o o - momentum o w,o-ratio 1 • u-z⟫ + 5/9*‖o-ratio 1 • u-w‖^3 ≤
      (14/15 + 1/135)*‖o-z‖^3 := by
  obtain ⟨hd,he,hp,hi⟩ := radial h
  let t := scale 1 * ‖u‖
  have ht : 0 ≤ t := mul_nonneg (scale_pos 1).le (norm_nonneg u)
  have hs := start_gap ht hd he hp
  have hc : ‖w-o‖ = t := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ ht
      rw [← hd]
      simp [momentum,norm_smul,sq]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← hd]
    simp [momentum,norm_smul,sq]
  have hb : remainderAt o w o = 2*t^3 := by
    rw [remainderAt,← neg_sub w o,inner_neg_right,real_inner_self_eq_norm_sq,sub_self,
      norm_zero,hc]
    ring
  have hv : remainderAt o o z = ‖o-z‖^3 := by simp [remainderAt,norm_sub_rev z o]
  have hr := real_inner_le_norm (momentum o o - momentum o w) (o-z)
  rw [hd,inner_sub_right] at hr
  rw [start_speed] at hi
  have hn : 0 ≤ (t-1/6*‖o-z‖)^2 * (0.8*t+1/15*‖o-z‖) := by positivity
  have hz := identity o o w z
  rw [hb,hv,inner_sub_right] at hz
  rw [start_coeff,inner_sub_right,inner_sub_right,hi]
  unfold t at *
  linarith only [hz,hr,hn,pow_nonneg ht 3,pow_nonneg (norm_nonneg (o-z)) 3,
    pow_le_pow_left₀ (norm_nonneg _) hs 3]

end AcceleratedCubic.Consecutive
