/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.Ring.InverseBounds
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inversion after a bounded linear perturbation

For a bounded linear map into a complete normed ring, one ball about zero
controls both the inverse correction and the difference of corrections.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E A : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing A] [NormedSpace 𝕜 A]
  [CompleteSpace A]

/-- An intertwining map for invertible operators also intertwines their inverses. -/
theorem map_ringInverse_apply_of_intertwine {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (J : E →L[𝕜] F) (U : E →L[𝕜] E) (V : F →L[𝕜] F)
    (hU : IsUnit U) (hV : IsUnit V) (h : ∀ x, J (U x) = V (J x)) (x : E) :
    J (Ring.inverse U x) = Ring.inverse V (J x) := by
  calc
    _ = (Ring.inverse V * V) (J (Ring.inverse U x)) := by
      rw [Ring.inverse_mul_cancel _ hV, one_apply_eq_self]
    _ = Ring.inverse V (J ((U * Ring.inverse U) x)) :=
      congrArg (fun y => Ring.inverse V y) (h (Ring.inverse U x)).symm
    _ = _ := by rw [Ring.mul_inverse_cancel _ hU, one_apply_eq_self]

theorem exists_inverse_perturbation_bounds (P : E →L[𝕜] A) (h1 : ‖(1 : A)‖ ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ x, ‖x‖ ≤ ρ → ‖P x‖ ≤ (1 : ℝ) / 2 ∧
        ‖Ring.inverse (1 + P x) - 1‖ ≤ 2 * ‖P‖ * ‖x‖) ∧
      ∀ x y, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ →
        ‖(Ring.inverse (1 + P x) - 1) - (Ring.inverse (1 + P y) - 1)‖ ≤
          4 * ‖P‖ * ‖x - y‖ := by
  let ρ : ℝ := (2 * (‖P‖ + 1))⁻¹
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall : ∀ x : E, ‖x‖ ≤ ρ → ‖P x‖ ≤ (1 : ℝ) / 2 := by
    intro x hx
    refine (P.le_opNorm x).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg P)).trans ?_)
    unfold ρ
    rw [mul_inv_le_iff₀ (by positivity)]
    linarith
  refine ⟨ρ, hρ, ?_, ?_⟩
  · intro x hx
    have hh := hsmall x hx
    have hlt : ‖P x‖ < 1 := hh.trans_lt (by norm_num)
    refine ⟨hh, (Ring.norm_inverse_sub_one_le_of_norm_sub_one_le h1 hlt
      (x := 1 + P x) (by rw [add_sub_cancel_left])).trans ?_⟩
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.le_opNorm x) (by norm_num : (0 : ℝ) ≤ 2))
    rw [div_le_iff₀ (sub_pos.mpr hlt)]
    nlinarith [norm_nonneg (P x)]
  · intro x y hx hy
    rw [sub_sub_sub_cancel_right]
    have h := Ring.norm_inverse_sub_inverse_le_of_norm_sub_one_le h1
      (by norm_num : (1 : ℝ) / 2 < 1) (x := 1 + P x) (y := 1 + P y)
      (by rw [add_sub_cancel_left]; exact hsmall x hx)
      (by rw [add_sub_cancel_left]; exact hsmall y hy)
    rw [add_sub_add_left_eq_sub, ← map_sub, show (((1 : ℝ) - 1 / 2)⁻¹) ^ 2 = 4 by norm_num] at h
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (P.le_opNorm _) (by norm_num))

end ContinuousLinearMap
