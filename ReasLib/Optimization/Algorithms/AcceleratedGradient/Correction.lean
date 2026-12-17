/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedGradient.InverseCurvature
public import ReasLib.Analysis.Convex.GradientStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# A gradient correction after an accelerated trial step

The algorithm takes an accelerated trial w, selects a point u no worse than
the trial, and takes one more gradient step. We keep the decrease at both
ends of each gradient step in the potential estimate.
-/

public section

noncomputable section

open scoped Gradient
open ReasLib.Analysis.Convex

namespace ReasLib.Optimization.AcceleratedGradientRecurrence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {L : NNReal} {γ : ℝ} {x₀ : E}
  (a : AcceleratedGradientRecurrence f (L : ℝ) 0 x₀ γ)

/-- The trial before the correction. -/
@[expose] def trial (k : ℕ) : E := a.y k - (1 / (L : ℝ)) • ∇ f (a.y k)

/-- A two-step method starting the correction at a point no worse than
the accelerated trial. -/
structure HasCorrection (u : ℕ → E) : Prop where
  comparison : ∀ k, f (u k) ≤ f (a.trial k)
  update : ∀ k, a.x (k+1) = u k - (1 / (L : ℝ)) • ∇ f (u k)

/-- Objective and center potential with the curvature weight. -/
@[expose] def energy (z : E) (k : ℕ) : ℝ :=
  a.inverseCurvatureWeight k * (2 * (L : ℝ) * (f (a.x k) - f z)) +
    (L : ℝ)^2 * ‖a.v k - z‖^2

theorem center_sq_step (z : E) (k : ℕ) :
    (L : ℝ)^2 * ‖a.v (k+1) - z‖^2 =
      (L : ℝ)^2 * ‖a.v k - z‖^2 + a.inverseCurvatureWeight (k+1) *
        (‖∇ f (a.y k)‖^2 - 2 * (L : ℝ) * a.alpha k *
          inner ℝ (∇ f (a.y k)) (a.v k - z)) := by
  have hl := a.L_pos
  have ha := a.alpha_pos k
  rw [a.center_zero, sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (mul_pos hl ha)), real_inner_smul_right, real_inner_comm,
    a.inverseCurvatureWeight_succ]
  field_simp
  ring

theorem interpolation_support (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (z : E) (k : ℕ) :
    f (a.y k) - f z ≤
      (1 - a.alpha k) * (f (a.x k) - f z) +
        a.alpha k * inner ℝ (∇ f (a.y k)) (a.v k - z) := by
  have h₁ := mul_le_mul_of_nonneg_left (gradient_support hc (hg (a.y k)) (a.x k))
    (sub_nonneg.mpr (a.alpha_mem_Ioo k).2.le)
  have h₂ := mul_le_mul_of_nonneg_left (gradient_support hc (hg (a.y k)) z) (a.alpha_pos k).le
  have he : (1 - a.alpha k) • (a.x k - a.y k) + a.alpha k • (z - a.y k) =
      -(a.alpha k • (a.v k - z)) := by
    rw [a.interpolation_zero]
    module
  have hi := congrArg (inner ℝ (∇ f (a.y k))) he
  rw [inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right] at hi
  linarith

variable {a} {u : ℕ → E}

namespace HasCorrection

theorem energy_decrease (h : a.HasCorrection u) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f)) (z : E) (k : ℕ) :
    a.energy z (k+1) + a.inverseCurvatureWeight (k+1) *
      (‖∇ f (a.trial k)‖^2 + ‖∇ f (u k)‖^2 + ‖∇ f (a.x (k+1))‖^2) ≤ a.energy z k := by
  have hp := a.L_pos
  have h₁ := gradient_step_decrease hc hg hl hp (show
    a.trial k = a.y k - (1 / (L : ℝ)) • ∇ f (a.y k) from rfl)
  have h₂ := gradient_step_decrease hc hg hl hp (h.update k)
  have h₃ := mul_le_mul_of_nonneg_left (h.comparison k) hp.le
  have h₄ := mul_le_mul_of_nonneg_left (a.interpolation_support hc hg z k) hp.le
  have ht :
      2 * (L : ℝ) * (f (a.x (k+1)) - f z) +
        (‖∇ f (a.trial k)‖^2 + ‖∇ f (u k)‖^2 + ‖∇ f (a.x (k+1))‖^2) ≤
      (1 - a.alpha k) * (2 * (L : ℝ) * (f (a.x k) - f z)) -
        (‖∇ f (a.y k)‖^2 - 2 * (L : ℝ) * a.alpha k *
          inner ℝ (∇ f (a.y k)) (a.v k - z)) := by
    linarith only [h₁, h₂, h₃, h₄]
  rw [energy, energy, a.inverseCurvatureWeight_update k, a.center_sq_step]
  linarith only [mul_le_mul_of_nonneg_left ht (a.inverseCurvatureWeight_pos (k+1)).le]

theorem energy_decrease_output (h : a.HasCorrection u) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f)) (z : E) (k : ℕ) :
    a.energy z (k+1) + 2 * a.inverseCurvatureWeight (k+1) *
      ‖∇ f (a.x (k+1))‖^2 ≤ a.energy z k := by
  refine le_trans ?_ (h.energy_decrease hc hg hl z k)
  rw [mul_assoc]
  have hm := gradient_step_nonincrease hc hg hl a.L_pos (h.update k)
  have he := mul_le_mul_of_nonneg_left
    (show 2 * ‖∇ f (a.x (k+1))‖^2 ≤
        ‖∇ f (a.trial k)‖^2 + ‖∇ f (u k)‖^2 + ‖∇ f (a.x (k+1))‖^2 by
      linarith [sq_nonneg ‖∇ f (a.trial k)‖]) (a.inverseCurvatureWeight_pos (k+1)).le
  linarith

end HasCorrection

variable (a)

/-- Carrying the previous output gradient in the potential accounts for
a correction from the current iterate instead of the trial. -/
def correctedEnergy (z : E) (k : ℕ) : ℝ :=
  a.energy z k + a.inverseCurvatureWeight k * ‖∇ f (a.x k)‖^2

theorem energy_lower (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f))
    {z : E} (hz : IsMinOn f Set.univ z) (k : ℕ) :
    a.inverseCurvatureWeight k * ‖∇ f (a.x k)‖^2 ≤ a.energy z k := by
  let x := a.x k
  let w := x - (1 / (L : ℝ)) • ∇ f x
  have hd := gradient_step_decrease hc hg hl a.L_pos
    (show w = x - (1 / (L : ℝ)) • ∇ f x from rfl)
  have hgap : ‖∇ f x‖^2 ≤ 2 * (L : ℝ) * (f x - f z) := by
    refine (le_add_of_nonneg_right (sq_nonneg ‖∇ f w‖)).trans (hd.trans ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (isMinOn_univ_iff.mp hz w) _)
      (mul_nonneg (by norm_num) a.L_pos.le)
  rw [energy]
  exact (mul_le_mul_of_nonneg_left hgap (a.inverseCurvatureWeight_pos k).le).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem correctedEnergy_nonneg {z : E} (hz : IsMinOn f Set.univ z) (k : ℕ) :
    0 ≤ a.correctedEnergy z k := by
  have h := sub_nonneg.mpr (isMinOn_univ_iff.mp hz (a.x k))
  have hp := a.inverseCurvatureWeight_pos k
  have hl := a.L_pos
  unfold correctedEnergy energy
  positivity

variable {a}

theorem HasCorrection.correctedEnergy_step (h : a.HasCorrection u)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (∇ f x) x)
    (hl : LipschitzWith L (∇ f)) (z : E) (k : ℕ) :
    a.correctedEnergy z (k+1) + a.inverseCurvatureWeight (k+1) *
      ‖∇ f (u k)‖^2 ≤ a.energy z k := by
  rw [correctedEnergy]
  linarith only [h.energy_decrease hc hg hl z k,
    mul_nonneg (a.inverseCurvatureWeight_pos (k+1)).le (sq_nonneg ‖∇ f (a.trial k)‖)]

theorem HasCorrection.correctedEnergy_decrease (h : a.HasCorrection u)
    (hselect : ∀ k, u k = a.x k ∨ u k = a.trial k) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (∇ f x) x) (hl : LipschitzWith L (∇ f)) (z : E) (k : ℕ) :
    a.correctedEnergy z (k+1) + (a.inverseCurvatureWeight k + a.inverseCurvatureWeight (k+1)) *
      ‖∇ f (u k)‖^2 ≤ a.correctedEnergy z k := by
  have hw : a.inverseCurvatureWeight k ≤ a.inverseCurvatureWeight (k+1) := by
    rw [a.inverseCurvatureWeight_add k]
    exact le_add_of_nonneg_right (one_div_pos.mpr (a.alpha_pos k)).le
  have hu : a.inverseCurvatureWeight k * ‖∇ f (u k)‖^2 ≤
      a.inverseCurvatureWeight k * ‖∇ f (a.x k)‖^2 +
      a.inverseCurvatureWeight (k+1) * ‖∇ f (a.trial k)‖^2 := by
    rcases hselect k with he|he <;> rw [he]
    · exact le_add_of_nonneg_right (mul_nonneg (a.inverseCurvatureWeight_pos _).le (sq_nonneg _))
    · exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (a.inverseCurvatureWeight_pos _).le (sq_nonneg _)))
  rw [correctedEnergy, correctedEnergy]
  linarith only [hu, h.energy_decrease hc hg hl z k]

end ReasLib.Optimization.AcceleratedGradientRecurrence
