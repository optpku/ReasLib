/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Pinned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilting the common reply

The translated continuation belongs to the family used in the reply.
Its slope in the new direction is bounded by the added linear term, so
all points on one entire side can be answered before the continuation
has been selected.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace

variable {d k j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Trace

variable (w : Trace E d (k+1)) {u : E}

def tilt (u x : E) := w.reply (across u x) + b k * ⟪u,x⟫

def join (u : E) (g : E → ℝ) (x : E) := max (w.tilt u x) (g (x + s (k+1) • u))

private theorem tilt_bound (hu : ‖u‖ = 1) (x : E) :
    p k * ‖across u x‖ + b k * ⟪u,x⟫ ≤ p (k+1) * ‖x‖ := by
  have sq := mul_le_mul_of_nonneg_right (budget k) (sq_nonneg ‖x‖)
  rw [← axis_split hu x] at sq
  by_contra! h
  have he := pow_lt_pow_left₀ h (mul_nonneg (p_pos _).le (norm_nonneg _)) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, ← axis_split hu x] at he
  linarith only [he, sq, sq_nonneg (p k * ⟪u,x⟫ - b k * ‖across u x‖)]

theorem tilt_fits (hu : w.Free u) : Fits w (p (k+1)) (w.tilt u) where
  convex := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a t ha ht hat
    have hl := w.reply_fits.convex.2 (Set.mem_univ (across u x)) (Set.mem_univ (across u y))
      ha ht hat
    simp only [tilt, map_add, map_smul, inner_add_right, real_inner_smul_right,
      smul_eq_mul] at hl ⊢
    linarith only [hl]
  lip x y := by
    have hl := w.reply_fits.lip (across u x) (across u y)
    have hb := tilt_bound (k := k) hu.1 (x-y)
    rw [map_sub, inner_sub_right] at hb
    unfold tilt
    linarith only [hl,hb]
  cap j hj := by
    rw [tilt, across_eq (hu.2 j hj), hu.2 j hj, mul_zero, add_zero]
    exact w.reply_fits.cap j hj

theorem tilt_reply {x : E} (hx : ⟪u,x⟫ = 0) : w.tilt u x = w.reply x := by
  rw [tilt, across_eq hx, hx, mul_zero, add_zero]

variable {g : E → ℝ}

theorem join_fits (hk : k < d) (hu : w.Free u) (hg : Fits (w.push hk hu) (p k) g) :
    Fits w (p (k+1)) (w.join u g) := by
  have ht := w.tilt_fits hu
  have hy := w.translate_fits hk hu hg
  constructor
  · exact ht.convex.sup hy.convex
  · intro x y
    unfold join
    rw [sub_le_iff_le_add]
    apply max_le
    · exact (sub_le_iff_le_add.mp (ht.lip x y)).trans (add_le_add le_rfl (le_max_left _ _))
    exact (sub_le_iff_le_add.mp ((hy.lip x y).trans (mul_le_mul_of_nonneg_right
      (grow k) (norm_nonneg _)))).trans (add_le_add le_rfl (le_max_right _ _))
  · intro j hj
    exact max_le (ht.cap j hj) (hy.cap j hj)

theorem join_last (hk : k < d) (hu : w.Free u) (hg : Fits (w.push hk hu) (p k) g)
    {x : E} (hx : 0 ≤ ⟪u,x⟫) : w.join u g x = w.tilt u x := by
  let f : w.Family := ⟨_, w.translate_fits hk hu hg⟩
  have hf := f.property.lip x (across u x)
  rw [across_apply, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hx, hu.1, mul_one] at hf
  refine max_eq_left (show f.val x ≤ w.reply (across u x) + b k * ⟪u,x⟫ from ?_)
  rw [← across_apply] at hf
  linarith only [hf, w.below f (across u x), mul_le_mul_of_nonneg_right (b_le k) hx]

end Trace

end ValueAdversary.Orthogonal.Centers
