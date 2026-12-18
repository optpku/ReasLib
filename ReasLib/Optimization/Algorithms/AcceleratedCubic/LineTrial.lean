/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From supporting planes to normalized one-dimensional data

A is the old weight and B = A+a. The trial t = r gives the sign of the
motion from the interpolation point. The test at an arbitrary t then
supplies the scalar inequality with the minimum value subtracted.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

open RadialStep (weight)

variable {j : ℕ} {R X Y Z x y r q : ℝ}

variable {L A B a F : ℝ}

theorem of_trial (hL : 0 < L) (ha : 0 < a)
    (hA : A = total j) (hB : B = total (j+1)) (hs : A+a=B)
    (hmin : F ≤ Y) (hZ : Z ≤ X)
    (hd : a*(Z-Y) = L*force r q * (x-y))
    (hm : a*Y + L*force r q*(R-y) ≤ a*F)
    (ht : ∀ t : ℝ, B*Y ≤ A*Z + a*Y + L*force r q*(t-y) + weight j*L*|t-r|^3) :
    Step j R ((X-F)/L) ((Y-F)/L) ((Z-F)/L) x y r q := by
  subst A B
  have he : total (j+1)-total j = a := by linarith only [hs]
  constructor
  · exact div_nonneg (sub_nonneg.mpr hmin) hL.le
  · exact div_le_div_of_nonneg_right (sub_le_sub_right hZ F) hL.le
  · rw [he, ← mul_div_assoc, div_le_iff₀ hL]
    linarith only [hd,hm]
  · rw [he, ← mul_div_assoc, div_le_iff₀ hL]
    linarith only [hm]
  · have h := ht r
    rw [sub_self, abs_zero, zero_pow (by decide : 3 ≠ 0)] at h
    rw [he]
    apply nonpos_of_mul_nonpos_right _ hL
    linarith only [mul_le_mul_of_nonneg_left h ha.le, congrArg (total j * ·) hd,
      congrArg (a*Y * ·) hs, congrArg (L*force r q*y * ·) hs]
  · intro t
    rw [← mul_div_assoc, ← mul_div_assoc, add_assoc, ← sub_le_iff_le_add', ← sub_div,
      div_le_iff₀ hL]
    linarith only [ht t,hm,congrArg (F * ·) hs]

theorem initial (h : X ≤ 0 ∨ 0 ≤ x ∧ x ≤ R) : Safe 1 R X x 0 := by
  rcases h with hx|⟨hx,hr⟩
  · exact ⟨le_rfl, Or.inl (by norm_num [Full,total]; exact hx)⟩
  exact ⟨le_rfl, Or.inr ⟨hx,hr,by norm_num [total]⟩⟩

end AcceleratedCubic.Line
