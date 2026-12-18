/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Tilt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short orthogonal part of the final displacement

The first at most eight directions are mutually perpendicular. The
remainder can be charged at the full slope budget. For the short part
one uses the smaller slope of the reply and the exact displacement
along the newest axis.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace

variable {d k j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Trace

def Part (w : Trace E d k) (z : E) (j : ℕ) : Prop :=
  ∃ y : E, ‖y‖^2 ≤ mass j * s k ^ 2 ∧ ‖z-y‖ ≤ rad k * (0.67539:ℝ)^j ∧
    (k < j → z = y ∧ ‖y‖^2 ≤ mass (k+1) * s k ^ 2) ∧
    ∀ i, i+j ≤ 8 → ⟪y,w.c i⟫ = 0

def Near (w : Trace E d k) (z : E) := ∀ j, j ≤ 8 → w.Part z j

theorem full {w : Trace E d k} {z : E} (h : w.Part z 8) : ‖z‖ ≤ rad k := by
  obtain ⟨y,hy,hr,_⟩ := h
  have hs := s_pos k
  have hb : ‖y‖ ≤ 1.35474 * s k := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    unfold mass at hy
    linarith only [hy, sq_nonneg (s k)]
  have ht := norm_add_le (z-y) y
  rw [sub_add_cancel] at ht
  unfold rad at hr ⊢
  linarith only [ht,hr,hb,hs]

theorem start {w : Trace E d k} {z : E} (h : w.Part z 8) : w.Part z 0 := by
  refine ⟨0, ?_, ?_, by simp, by simp⟩
  · simp [mass]
  simpa using full h

variable (w : Trace E d (k+1)) {u z : E}

theorem part_shift (hk : k < d) (hu : w.Free u) (h : (w.push hk hu).Near z)
    (j : ℕ) (hj : j < 8) : w.Part (z - s (k+1) • u) (j+1) := by
  obtain ⟨y,hy,hr,hz,ho⟩ := h j hj.le
  have hyu := w.next_orth (u := u) (y := y) (ho 1 (by omega))
  have huy : ⟪y,u⟫ = 0 := by rwa [real_inner_comm]
  refine ⟨y - s (k+1) • u, ?_, ?_, ?_, ?_⟩
  · rw [norm_sub_sq_real, real_inner_smul_right, huy, norm_smul, hu.1,
      Real.norm_of_nonneg (s_pos _).le, mass_step]
    rw [s_step k] at hy
    linarith only [hy]
  · rw [sub_sub_sub_cancel_right, pow_succ]
    unfold rad at hr ⊢
    rw [s_step k] at hr
    linarith only [hr]
  · intro ht
    obtain ⟨rfl,ht'⟩ := hz (by omega)
    refine ⟨rfl, ?_⟩
    rw [norm_sub_sq_real, real_inner_smul_right, huy, norm_smul, hu.1,
      Real.norm_of_nonneg (s_pos _).le, mass_step (k+1)]
    rw [s_step k] at ht'
    linarith only [ht']
  · intro i hi
    have hi' : ⟪y,w.c i + s (k+1) • u⟫ = 0 := ho (i+1) (by omega)
    rw [inner_add_right, real_inner_smul_right, huy, mul_zero, add_zero] at hi'
    rw [inner_sub_left, real_inner_smul_left, hu.2 i (by omega), mul_zero, sub_zero, hi']

theorem shift_near (hk : k < d) (hu : w.Free u) (h : (w.push hk hu).Near z) :
    w.Near (z - s (k+1) • u) := by
  intro j hj
  cases j with
  | zero => exact start (w.part_shift hk hu h 7 (by decide))
  | succ j => exact w.part_shift hk hu h j hj

theorem join_low (hk : k < d) (hu : w.Free u) (h : (w.push hk hu).Near z)
    {g : E → ℝ} (hg : g z ≤ -1) : w.join u g (z - s (k+1) • u) ≤ -1 := by
  unfold join
  rw [sub_add_cancel]
  refine max_le ?_ hg
  obtain ⟨y,hy,hr,hz,ho⟩ := h 7 (by decide)
  have hyu := w.next_orth (u := u) (y := y) (ho 1 (by decide))
  have hs := s_pos k
  have hb : ‖y‖ ≤ short k * s k := by
    have ha : 0 < short k := by unfold short; split_ifs <;> norm_num
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    by_cases hj : k ≤ 1
    · have hl := (hz (by omega)).2
      interval_cases k
      · norm_num [short,mass] at hl ⊢
        exact hl
      norm_num [short,mass] at hl ⊢
      linarith only [hl,sq_nonneg (s 1)]
    unfold mass at hy
    rw [show short k = 1.35322 by unfold short; split_ifs <;> first | rfl | omega]
    linarith only [hy, sq_nonneg (s k)]
  have hr' : ‖z-y‖ ≤ residue k * s k := by
    unfold residue
    split
    · next h => rw [(hz h).1, sub_self,norm_zero,zero_mul]
    unfold rad at hr
    linarith only [hr]
  have h₁ := (w.tilt_fits hu).lip (z - s (k+1) • u) (y - s (k+1) • u)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ : w.tilt u (y - s (k+1) • u) = w.reply y - b k * s (k+1) := by
    rw [tilt, across_apply, inner_sub_right, hyu, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu.1, one_pow, mul_one, zero_sub, neg_smul,
      sub_neg_eq_add, sub_add_cancel, mul_neg, ← sub_eq_add_neg]
  rw [h₂] at h₁
  linarith only [h₁, w.reply_fits.bound y, mul_le_mul_of_nonneg_left hb (p_pos k).le,
    mul_le_mul_of_nonneg_left hr' (p_pos (k+1)).le, margin k]

end Trace

end ValueAdversary.Orthogonal.Centers
