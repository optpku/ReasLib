/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.Radii
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reserving a small part of the cubic energy on a line

Before a change of direction, use a weight A - 1 for the objective
gap. A reserve of r³/A covers the difference between the interpolation
weights and these smaller coefficients. The loss at the first step is
handled by a separate test at 8/5 of the new radius.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

open RadialStep (weight)

def total (j : ℕ) : ℝ := (j:ℝ) * (j+1) * (j+2) / 6

theorem total_next (j : ℕ) : total (j+1) = ((j:ℝ)+1) * (j+2) * (j+3) / 6 := by
  simp only [total, Nat.cast_add, Nat.cast_one]
  ring

theorem total_one {j : ℕ} (hj : 1 ≤ j) : 1 ≤ total j := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold total
  linarith only [h, pow_le_pow_left₀ zero_le_one h 2, pow_le_pow_left₀ zero_le_one h 3]

theorem total_growth (j : ℕ) : total j < total (j+1) := by
  rw [total_next, total]
  linarith only [show 0 < ((j:ℝ)+1)*(j+2) by positivity]

theorem next_floor {j : ℕ} (hj : 1 ≤ j) : 4 ≤ total (j+1) := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [total_next]
  linarith only [h,pow_le_pow_left₀ zero_le_one h 2,pow_le_pow_left₀ zero_le_one h 3]

theorem weight_bounds (j : ℕ) : 0 ≤ weight j ∧ weight j ≤ 1 := by
  unfold weight
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [Nat.cast_nonneg (α := ℝ) j]

private theorem space {j : ℕ} (hj : 2 ≤ j) :
    (total (j+1) - 1) * weight j ≤ total (j+1) - 4 ∧
    9 * (j:ℝ) ≤ 3 * total (j+1) - 12 := by
  have h : (2:ℝ) ≤ j := by exact_mod_cast hj
  let t := (j:ℝ)-2
  have ht : 0 ≤ t := sub_nonneg.mpr h
  rw [total_next, weight, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h₁ : 0 ≤ 252 + 593*t + 279*t^2 + 49*t^3 + 3*t^4 := by positivity
  have h₂ : 0 ≤ 29*t + 12*t^2 + t^3 := by positivity
  unfold t at h₁ h₂
  constructor
  · linarith only [h₁]
  linarith only [h₂]

theorem reserve {j : ℕ} (hj : 2 ≤ j) {r q : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) :
    (total (j+1)-1) * (3*(r^2-q^2)*q + weight j*(q-r)^3)
    + total (j+1)*(2*q^3-2*r^3) + q^3 ≤ total (j+1) * (r^3 / total j) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he : total (j+1) * (r^3 / total j) = (1+3/(j:ℝ))*r^3 := by
    rw [total_next, total]
    field_simp
  rw [he]
  have hc : 9*r^2*(q-r) ≤ 9*(j:ℝ)*r*(q-r)^2 + 3/(j:ℝ)*r^3 := by
    field_simp
    linarith only [mul_nonneg hr (sq_nonneg (3*(j:ℝ)*(q-r) - 1.5*r)), pow_nonneg hr 3]
  obtain ⟨h₁,h₂⟩ := space hj
  have hd := sub_nonneg.mpr hrq
  linarith only [hc, mul_le_mul_of_nonneg_right h₁ (pow_nonneg hd 3),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hr (sq_nonneg (q-r)))]

end AcceleratedCubic.Line
