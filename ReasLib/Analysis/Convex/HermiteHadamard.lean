/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Hermite–Hadamard inequalities

Pair each point of a real interval with its reflection in the midpoint.
For a convex function the sum of these two values lies between twice its
midpoint value and the sum of its endpoint values. Integration gives both
bounds, including the case of an interval of length zero.
-/

public section

open MeasureTheory Set intervalIntegral

namespace ConvexOn

variable {a b : ℝ} {f : ℝ → ℝ}

/-- Bounds on a symmetric pair of function values. -/
theorem midpoint_le_add_reflection_le (hf : ConvexOn ℝ (Icc a b) f)
    {x : ℝ} (hx : x ∈ Icc a b) :
    2 * f ((a + b) / 2) ≤ f x + f (a + b - x) ∧ f x + f (a + b - x) ≤ f a + f b := by
  have hab := hx.1.trans hx.2
  have hy : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  constructor
  · have h := hf.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show 1 / 2 * x + 1 / 2 * (a + b - x) = (a + b) / 2 by ring] at h
    linarith only [h]
  · rcases hab.eq_or_lt with h | h
    · subst b
      simp only [Icc_self, mem_singleton_iff] at hx
      simp [hx]
    have h₁ := div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hab)
    have h₂ := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab)
    have h₃ : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self (sub_ne_zero.mpr h.ne')]
    have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have H := add_le_add (hf.2 ha hb h₁ h₂ h₃) (hf.2 hb ha h₁ h₂ h₃)
    simp only [smul_eq_mul] at H
    have hba := sub_pos.mpr h
    rw [show (b - x) / (b - a) * a + (x - a) / (b - a) * b = x by field_simp; ring,
        show (b - x) / (b - a) * b + (x - a) / (b - a) * a = a + b - x by field_simp; ring] at H
    linarith only [H, congrArg (· * (f a + f b)) h₃]

theorem hermiteHadamard (hf : ConvexOn ℝ (Icc a b) f) (hab : a ≤ b)
    (hi : IntervalIntegrable f volume a b) :
    (b - a) * f ((a + b) / 2) ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ (b - a) * ((f a + f b) / 2) := by
  have hr : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    simpa using (hi.comp_sub_left (a + b)).symm
  have hs := hi.add hr
  have h₁ := integral_mono_on hab intervalIntegrable_const hs
    (fun _ hx => (hf.midpoint_le_add_reflection_le hx).1)
  have h₂ := integral_mono_on hab hs intervalIntegrable_const
    (fun _ hx => (hf.midpoint_le_add_reflection_le hx).2)
  simp only [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi hr, integral_comp_sub_left,
    add_sub_cancel_right, add_sub_cancel_left] at h₁ h₂
  constructor <;> linarith only [h₁, h₂]

end ConvexOn
