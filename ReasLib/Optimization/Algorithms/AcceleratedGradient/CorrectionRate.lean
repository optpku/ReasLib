/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedGradient.Correction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic bounds on the squared minimum gradient

For the monotone correction in Nesterov, Lectures on Convex Optimization,
second edition, §2.2, scheme (2.2.32), one can sample either the final
iterates or the correction points. The two bounds use different telescoping
estimates and have the same leading constant.
-/

public section

open scoped Gradient

namespace ReasLib.Optimization.AcceleratedGradientRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal} {x₀ : E}

variable (a : AcceleratedGradientRecurrence f (L : ℝ) 0 x₀ (3 * (L : ℝ)))

theorem energy_zero_le (hg : ∀ x, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f)) {z : E} (hz : IsMinOn f Set.univ z) :
    a.energy z 0 ≤ (4 / 3 : ℝ) * ((L : ℝ) * ‖x₀ - z‖)^2 := by
  have hp := a.L_pos
  have ht := ReasLib.Analysis.Calculus.gap_le_half_mul_sqdist_of_isMinOn hg hl z hz x₀
  have hi : (L : ℝ) / (3 * (L : ℝ)) = (1 / 3 : ℝ) := by field_simp
  rw [energy, a.x_zero, a.v_zero, a.inverseCurvatureWeight_zero, hi]
  linarith [mul_le_mul_of_nonneg_left ht hp.le]

private theorem weight_lower (k : ℕ) :
    ((k : ℝ) + 1)^2 / 4 ≤ a.inverseCurvatureWeight k :=
  a.inverseCurvatureWeight_lower (by linarith [a.L_pos]) k

private theorem cubic_output (k : ℕ) (hk : 1 ≤ k) :
    ((k+1 : ℕ) + (2 : ℝ))^3 / 9 - ((k : ℝ) + 2)^3 / 9 ≤
      2 * a.inverseCurvatureWeight (k+1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := a.weight_lower (k+1)
  push_cast at h ⊢
  nlinarith [sq_nonneg (k : ℝ)]

private theorem cubic_correction (k : ℕ) :
    ((k+1 : ℕ) + (2 : ℝ))^3 / 9 - ((k : ℝ) + 2)^3 / 9 ≤
      a.inverseCurvatureWeight (k+1) + a.inverseCurvatureWeight (k+1+1) := by
  have h₁ := a.weight_lower (k+1)
  have h₂ := a.weight_lower (k+1+1)
  push_cast at h₁ h₂ ⊢
  nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]

variable {a} {u : ℕ → E}

/-- Squared gradient bound for the first T outputs. The initial point
need not participate in the minimum. -/
theorem HasCorrection.output_bound (h : a.HasCorrection u)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f)) {z : E} (hz : IsMinOn f Set.univ z)
    {q : ℝ} (hq : 0 ≤ q) {T : ℕ} (hT : 1 ≤ T)
    (hb : ∀ k, 1 ≤ k → k ≤ T → q ≤ ‖∇ f (a.x k)‖^2) :
    q * ((T : ℝ) + 2)^3 ≤ 12 * ((L : ℝ) * ‖x₀ - z‖)^2 := by
  have hinv (k : ℕ) (hk : 1 ≤ k) (hkt : k ≤ T) :
      a.energy z k + ((k : ℝ) + 2)^3 / 9 * q ≤
        a.energy z 0 + a.inverseCurvatureWeight k * q := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hw : 1 ≤ a.inverseCurvatureWeight 1 := by
        convert a.weight_lower 1 using 1
        norm_num
      have hx := mul_le_mul_of_nonneg_left (hb 1 le_rfl hkt) (a.inverseCurvatureWeight_pos 1).le
      norm_num
      linarith only [hx, h.energy_decrease_output hc hg hl z 0,
        mul_le_mul_of_nonneg_right hw hq]
    | succ k hk ih =>
      have hm := mul_le_mul_of_nonneg_right (a.cubic_output k hk) hq
      have hx := mul_le_mul_of_nonneg_left (hb (k+1) (Nat.succ_pos _) hkt)
        (a.inverseCurvatureWeight_pos (k+1)).le
      have hw : a.inverseCurvatureWeight k ≤ a.inverseCurvatureWeight (k+1) := by
        rw [a.inverseCurvatureWeight_add]
        exact le_add_of_nonneg_right (one_div_pos.mpr (a.alpha_pos k)).le
      linarith only [hm, hx, mul_le_mul_of_nonneg_right hw hq,
        h.energy_decrease_output hc hg hl z k, ih (Nat.le_of_succ_le hkt)]
  have hend := (mul_le_mul_of_nonneg_left (hb T hT le_rfl)
    (a.inverseCurvatureWeight_pos T).le).trans (a.energy_lower hc hg hl hz T)
  linarith only [hend, hinv T hT le_rfl, a.energy_zero_le hg hl hz]

/-- Squared gradient bound for the points selected for correction.
The sample at index T is taken before computing the next output. -/
theorem HasCorrection.selection_bound (h : a.HasCorrection u)
    (hselect : ∀ k, u k = a.x k ∨ u k = a.trial k)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f)) {z : E} (hz : IsMinOn f Set.univ z)
    {q : ℝ} (hq : 0 ≤ q) {T : ℕ} (hb : ∀ k, k ≤ T → q ≤ ‖∇ f (u k)‖^2) :
    q * ((T : ℝ) + 2)^3 ≤ 12 * ((L : ℝ) * ‖x₀ - z‖)^2 := by
  have hinv (k : ℕ) (hkt : k ≤ T) :
      a.correctedEnergy z (k+1) + ((k : ℝ) + 2)^3 / 9 * q ≤ a.energy z 0 := by
    induction k with
    | zero =>
      have hw : 1 ≤ a.inverseCurvatureWeight 1 := by
        convert a.weight_lower 1 using 1
        norm_num
      have hx := mul_le_mul_of_nonneg_left (hb 0 hkt) (a.inverseCurvatureWeight_pos 1).le
      norm_num
      linarith only [hq, hx, h.correctedEnergy_step hc hg hl z 0,
        mul_le_mul_of_nonneg_right hw hq]
    | succ k ih =>
      have hm := mul_le_mul_of_nonneg_right (a.cubic_correction k) hq
      have hx := mul_le_mul_of_nonneg_left (hb (k+1) hkt)
        (add_nonneg (a.inverseCurvatureWeight_pos (k+1)).le
          (a.inverseCurvatureWeight_pos (k+1+1)).le)
      linarith only [hm, hx, h.correctedEnergy_decrease hselect hc hg hl z (k+1),
        ih (Nat.le_of_succ_le hkt)]
  linarith only [hinv T le_rfl, a.correctedEnergy_nonneg hz (T+1), a.energy_zero_le hg hl hz]

end ReasLib.Optimization.AcceleratedGradientRecurrence
