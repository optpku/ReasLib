/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedGradient.Recurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse curvature of accelerated gradient recurrences

For zero strong convexity the scaled inverse curvature is the natural
weight in a telescoping estimate. For initial curvature at most four
times L, the weight is at least (k+1)²/4 after k steps.
-/

public section

open scoped Gradient

namespace ReasLib.Optimization.AcceleratedGradientRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L γ : ℝ} {x₀ : E}
  (a : AcceleratedGradientRecurrence f L 0 x₀ γ)

/-- Smoothness constant divided by the current curvature. -/
noncomputable def inverseCurvatureWeight (k : ℕ) : ℝ := L / a.gamma k

theorem curvature_pos (k : ℕ) : 0 < a.gamma k := by
  have he := a.gamma_sub_mu_eq_weight_mul_initial_gap k
  simp only [sub_zero] at he
  rw [he]
  exact mul_pos (a.weight_pos k) a.gamma0_pos

theorem inverseCurvatureWeight_pos (k : ℕ) : 0 < a.inverseCurvatureWeight k :=
  div_pos a.L_pos (a.curvature_pos k)

@[simp] theorem inverseCurvatureWeight_zero : a.inverseCurvatureWeight 0 = L / γ := by
  rw [inverseCurvatureWeight, a.gamma_zero]

theorem inverseCurvatureWeight_succ (k : ℕ) :
    a.inverseCurvatureWeight (k+1) = (1 / a.alpha k) ^ 2 := by
  have ha := a.alpha_pos k
  have h := a.L_pos
  rw [inverseCurvatureWeight, a.gamma_succ_eq_L_mul_sq]
  field_simp

theorem inverseCurvatureWeight_update (k : ℕ) :
    a.inverseCurvatureWeight k = (1 - a.alpha k) * a.inverseCurvatureWeight (k+1) := by
  have hc := sub_pos.mpr (a.alpha_mem_Ioo k).2
  have hg := a.curvature_pos k
  rw [inverseCurvatureWeight, inverseCurvatureWeight, a.gamma_succ, mul_zero, add_zero]
  field_simp

theorem inverseCurvatureWeight_add (k : ℕ) :
    a.inverseCurvatureWeight (k+1) = a.inverseCurvatureWeight k + 1 / a.alpha k := by
  have ha := a.alpha_pos k
  rw [a.inverseCurvatureWeight_update k, a.inverseCurvatureWeight_succ]
  field_simp
  ring

theorem inverseCurvatureWeight_lower (hγ : γ ≤ 4 * L) (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 / 4 ≤ a.inverseCurvatureWeight k := by
  induction k with
  | zero =>
    rw [a.inverseCurvatureWeight_zero, le_div_iff₀ a.gamma0_pos]
    norm_num
    linarith
  | succ k ih =>
    have h := a.inverseCurvatureWeight_add k
    rw [a.inverseCurvatureWeight_succ] at h
    have hp := one_div_pos.mpr (a.alpha_pos k)
    have hb : ((k : ℝ) + 2) / 2 ≤ 1 / a.alpha k := by
      have hkp : 0 < 1 / a.alpha k + (k : ℝ) / 2 := by positivity
      apply le_of_mul_le_mul_right _ hkp
      nlinarith
    rw [a.inverseCurvatureWeight_succ, Nat.cast_succ]
    nlinarith [sq_le_sq₀ (by positivity) hp.le |>.mpr hb]

theorem interpolation_zero (k : ℕ) :
    a.y k = a.alpha k • a.v k + (1 - a.alpha k) • a.x k := by
  have hg := a.curvature_pos k
  rw [a.y_eq, a.gamma_succ, mul_zero, add_zero, add_zero, smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

theorem center_zero (k : ℕ) :
    a.v (k+1) = a.v k - (1 / (L * a.alpha k)) • ∇ f (a.y k) := by
  have h := a.L_pos
  have ha := a.alpha_pos k
  have hg := a.curvature_pos (k+1)
  have he : (1 - a.alpha k) * a.gamma k = a.gamma (k+1) := by
    simpa using (a.gamma_succ k).symm
  rw [a.v_succ, mul_zero, zero_smul, add_zero, he, smul_sub, smul_smul, smul_smul,
    one_div, inv_mul_cancel₀ hg.ne', one_smul]
  rw [a.gamma_succ_eq_L_mul_sq]
  congr 2
  field_simp

end ReasLib.Optimization.AcceleratedGradientRecurrence
