/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Nonlinear Programming, §5.4.7.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Optimization.QuasiNewton.BroydenPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secant geometry in a fixed scaling

S is the scaled step. P and Y are the scaled matrix action and
gradient difference. Only the two pairings with S are needed.
-/

public section

namespace QuasiNewton.Broyden

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p d : ℝ}

theorem cauchy_sq (x y : E) : ⟪x,y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

theorem global_cross (P Y : E) (hp : 0 < p) (hd : 0 < d) :
    (‖P - (p / d) • Y‖ ^ 2 / p - ‖P‖ ^ 2 / p - p / d * (‖Y‖ ^ 2 / d)) ^ 2 ≤
      4 * (‖P‖ ^ 2 / p) * (p / d * (‖Y‖ ^ 2 / d)) := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hp hd)]
  have he : (‖P‖ ^ 2 - 2 * (p / d * ⟪P,Y⟫) + (p / d * ‖Y‖) ^ 2) / p -
      ‖P‖ ^ 2 / p - p / d * (‖Y‖ ^ 2 / d) = -2 * ⟪P,Y⟫ / d := by
    field_simp
    ring
  rw [he]
  field_simp
  nlinarith only [cauchy_sq P Y]

theorem local_cross (P Y S : E) (hp : 0 < p) (hd : 0 < d)
    (hP : ⟪S,P⟫ = p) (hY : ⟪S,Y⟫ = d) :
    (‖P‖ ^ 2 / p - ‖P - (p / d) • Y‖ ^ 2 / p - p / d * (‖Y‖ ^ 2 / d)) ^ 2 ≤
      4 * (‖P - (p / d) • Y‖ ^ 2 / p) * (p / d * (‖Y - S‖ ^ 2 / d)) := by
  let R := P - (p / d) • Y
  have hR : ⟪R,S⟫ = 0 := by
    rw [real_inner_comm]
    unfold R
    rw [inner_sub_right, real_inner_smul_right, hP, hY, div_mul_cancel₀ _ hd.ne', sub_self]
  have he : ‖P‖ ^ 2 / p - ‖R‖ ^ 2 / p - p / d * (‖Y‖ ^ 2 / d) = 2 * ⟪R,Y-S⟫ / d := by
    rw [inner_sub_right, hR, sub_zero]
    unfold R
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hp hd), inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [he]
  change (2 * ⟪R,Y-S⟫ / d) ^ 2 ≤ 4 * (‖R‖ ^ 2 / p) * (p / d * (‖Y-S‖ ^ 2 / d))
  field_simp
  nlinarith only [cauchy_sq R (Y-S)]

theorem value_error_sq (Y S : E) (hd : 0 < d) (hY : ⟪S,Y⟫ = d) :
    (‖Y‖ ^ 2 / d - 1) ^ 2 ≤ ‖Y - S‖ ^ 2 / d * (‖Y‖ ^ 2 / d) := by
  have h := cauchy_sq (Y - S) Y
  rw [inner_sub_left, hY, real_inner_self_eq_norm_sq] at h
  field_simp
  linarith only [h]

theorem residual_bound (P Y S : E) (hp : 0 < p) (hd : 0 < d) :
    ‖P - S‖ ^ 2 / d ≤
      4 * (p / d * (‖P - (p / d) • Y‖ ^ 2 / p) +
        (p / d - 1) ^ 2 * (‖Y‖ ^ 2 / d) + ‖Y - S‖ ^ 2 / d) := by
  have hn : ‖P - S‖ ≤ ‖P - (p / d) • Y‖ + ‖(p / d - 1) • Y‖ + ‖Y - S‖ := by
    calc
      _ = ‖P - (p / d) • Y + (p / d - 1) • Y + (Y - S)‖ := by
        rw [sub_smul, one_smul, sub_add_sub_cancel, sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsq {a b c e : ℝ} (ha : 0 ≤ a) (he : a ≤ b + c + e) :
      a ^ 2 ≤ 4 * (b ^ 2 + c ^ 2 + e ^ 2) := by
    nlinarith only [pow_le_pow_left₀ ha he 2, sq_nonneg (b-c), sq_nonneg (b-e), sq_nonneg (c-e),
      sq_nonneg b, sq_nonneg c, sq_nonneg e]
  have he := hsq (norm_nonneg _) hn
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at he
  rw [show p / d * (‖P - (p / d) • Y‖ ^ 2 / p) = ‖P - (p / d) • Y‖ ^ 2 / d by field_simp]
  rw [← mul_div_assoc, ← add_div, ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he hd.le

end QuasiNewton.Broyden
