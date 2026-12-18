/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preservation of the two energy alternatives on a line

A nonpositive supporting value Z allows passage to the full energy.
For positive Z the signed force is strictly negative and the new
estimating radius grows. The reduced energy then pays for the step.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

open RadialStep (weight)

variable {j : ℕ} {R X Y Z x y r q : ℝ}

private theorem test (hj : 1 ≤ j) (h₁ : j = 1 → r = 0) (hr : 0 ≤ r) (hrq : r ≤ q) :
    ∃ t : ℝ, (total (j+1)-1) * (force r q * t + weight j*|t-r|^3)
      + total (j+1)*(2*q^3-2*r^3) + q^3 ≤ total (j+1) * (r^3 / total j) := by
  have hq := hr.trans hrq
  rcases hj.eq_or_lt with e|h
  · subst j
    rw [h₁ rfl]
    refine ⟨8/5*q, ?_⟩
    rw [force, abs_of_nonneg hq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 8/5*q)]
    norm_num [total, weight]
    linarith only [pow_nonneg hq 3]
  refine ⟨q, ?_⟩
  rw [force,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hrq),← sq q]
  exact reserve h hr hrq

namespace Step

variable (h : Step j R X Y Z x y r q)
include h

theorem rise (hj : 1 ≤ j) (h₁ : j = 1 → r = 0) (hr : 0 ≤ r) (hp : 0 < Z)
    (hs : Early j R X x r) : 0 ≤ q ∧ Early (j+1) R Y y q := by
  obtain ⟨hx,hw,hc⟩ := hs
  have hA := total_one hj
  have hb := total_growth j
  have hB : 0 < total (j+1) := by linarith only [hb,hA]
  have ha := sub_pos.mpr hb
  have hg : force r q < 0 := by
    by_contra! hn
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hw)))
      ((mul_pos ha hp).trans_le h.prior)
  have hq : 0 ≤ q := by
    by_contra! hn
    rw [force, abs_of_neg hn] at hg
    linarith only [hg,sq_nonneg q,sq_nonneg r]
  have hᵣ : r ≤ q := by
    rw [force, abs_of_nonneg hq] at hg
    rw [← sq_le_sq₀ hr hq]
    linarith only [hg]
  refine ⟨hq,?_,?_,?_⟩
  · have hd := nonneg_of_mul_nonpos_right h.direction hg
    exact nonneg_of_mul_nonneg_right
      (show 0 ≤ total (j+1)*y by
        linarith only [hd,mul_nonneg (zero_le_one.trans hA) hx,mul_nonneg ha.le hr]) hB
  · have hu := nonpos_of_mul_nonneg_right ((mul_nonneg ha.le h.nonneg).trans h.current) hg
    exact sub_nonpos.mp hu
  obtain ⟨t,ht⟩ := test hj h₁ hr hᵣ
  have hz := mul_le_mul_of_nonneg_left h.support
    (mul_nonneg hB.le (sub_nonneg.mpr hA))
  have hv := mul_le_mul_of_nonneg_left (h.trial t) (show 0 ≤ total (j+1)-1 by linarith)
  apply (mul_le_mul_iff_right₀ hB).mp
  rw [mul_add, mul_div_cancel₀ _ hB.ne']
  have hm := mul_le_mul_of_nonneg_left hc hB.le
  have he : force r q = 3*(r^2-q^2) := by rw [force, abs_of_nonneg hq,sq q]
  have hu := h.prior
  have hn := mul_nonpos_of_nonpos_of_nonneg hg.le hx
  rw [he] at hv ht hu hn
  linarith only [hz,hv,ht,hm,hu,hn]

theorem preserve (hj : 1 ≤ j) (h₁ : j = 1 → r = 0)
    (hR : 0 ≤ R) (hs : Safe j R X x r) : Safe (j+1) R Y y q := by
  have hA := total_one hj
  have hp := zero_lt_one.trans_le hA
  have hr := hs.1
  suffices Full j R Z r ∨ (0 < Z ∧ Early j R X x r) by
    rcases this with hc|⟨hz,hc⟩
    · have ht := h.close hj hR hr hc
      exact ⟨ht.1, Or.inl ht.2⟩
    have ht := h.rise hj h₁ hr hz hc
    exact ⟨ht.1, Or.inr ht.2⟩
  rcases hs.2 with hf|hc
  · left
    unfold Full at hf ⊢
    linarith only [hf,mul_le_mul_of_nonneg_left h.support hp.le]
  rcases le_or_gt Z 0 with hz|hz
  · left
    unfold Full
    linarith only [hc.2.2,hz,div_nonneg (pow_nonneg hr 3) hp.le,
      mul_le_mul_of_nonneg_left h.support (sub_nonneg.mpr hA)]
  exact Or.inr ⟨hz,hc⟩

end Step

end AcceleratedCubic.Line
