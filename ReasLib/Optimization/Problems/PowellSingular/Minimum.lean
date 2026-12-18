/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.PowellSingular
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The unique minimizer of the Powell singular objective
-/

@[expose] public section

noncomputable section

namespace PowellSingular

local notation "X" => EuclideanSpace ℝ (Fin 4)

theorem nonneg (x : X) : 0 ≤ powellSingularFunction x := by
  unfold powellSingularFunction
  positivity

@[simp] theorem zero_iff (x : X) : powellSingularFunction x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold powellSingularFunction at h
    have ha := sq_nonneg (x 0 + 10*x 1)
    have hb := sq_nonneg (x 2 - x 3)
    have hc := show 0 ≤ (x 1 - 2*x 2)^4 by positivity
    have hd := show 0 ≤ (x 0 - x 3)^4 by positivity
    have h₁ : (x 0 + 10*x 1)^2 = 0 := by linarith
    have h₂ : (x 2 - x 3)^2 = 0 := by linarith
    have h₃ : (x 1 - 2*x 2)^4 = 0 := by linarith
    have h₄ : (x 0 - x 3)^4 = 0 := by linarith
    replace h₁ := sq_eq_zero_iff.mp h₁
    replace h₂ := sq_eq_zero_iff.mp h₂
    replace h₃ := eq_zero_of_pow_eq_zero h₃
    replace h₄ := eq_zero_of_pow_eq_zero h₄
    ext i
    fin_cases i <;> simp only [PiLp.zero_apply] <;> linarith! only [h₁,h₂,h₃,h₄]
  · rintro rfl
    norm_num [powellSingularFunction]

theorem minimizer_iff (x : X) : IsMinOn powellSingularFunction Set.univ x ↔ x = 0 := by
  rw [isMinOn_univ_iff]
  have h₀ := (zero_iff 0).mpr rfl
  constructor
  · intro h
    exact (zero_iff x).mp (le_antisymm ((h 0).trans_eq h₀) (nonneg _))
  · rintro rfl y
    rw [h₀]
    exact nonneg y

end PowellSingular
