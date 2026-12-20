/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Coordinate
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Proximal updates for consensus ADMM

For the unit-penalty consensus constraint `x = y`, the proximal centers for
the first and second blocks are `y - dual` and `x + dual`, respectively.
Completing the square shows that a proximal point at either center minimizes
the corresponding block of the augmented objective. The term canceled in
this comparison is finite, so the inequalities apply to extended-real costs.
-/

public section

namespace ADMM

/-- Completing the square for the first unit-penalty consensus block. -/
private lemma first_quadratic_decomposition {n : ℕ} (x y dual : Fin n → ℝ) :
    dotProduct (x - (y - dual)) (x - (y - dual)) / 2 =
      (dotProduct dual (x - y) + dotProduct (x - y) (x - y) / 2) +
        dotProduct dual dual / 2 := by
  have hd : x - (y - dual) = (x - y) + dual := by module
  rw [hd]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (x - y) dual]
  ring

/-- Completing the square for the second unit-penalty consensus block. -/
private lemma second_quadratic_decomposition {n : ℕ} (y x dual : Fin n → ℝ) :
    dotProduct (y - (x + dual)) (y - (x + dual)) / 2 =
      (dotProduct dual (x - y) + dotProduct (x - y) (x - y) / 2) +
        dotProduct dual dual / 2 := by
  have hd : y - (x + dual) = -((x - y) + dual) := by module
  rw [hd, neg_dotProduct, dotProduct_neg, neg_neg]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (x - y) dual]
  ring

/-- A proximal point at center `y - dual` minimizes the first block of the
unit-penalty consensus augmented objective. The square-completion constant
is finite, so cancellation also applies to infinite objective values. -/
theorem firstBlock_le_of_isProxPoint {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {x y dual : Fin n → ℝ} (hx : IsProxPoint φ (y - dual) x) (z : Fin n → ℝ) :
    φ x + ((dotProduct dual (x - y) + dotProduct (x - y) (x - y) / 2 : ℝ) : EReal) ≤
      φ z + ((dotProduct dual (z - y) + dotProduct (z - y) (z - y) / 2 : ℝ) : EReal) := by
  obtain ⟨_, _, hmin⟩ := isProxPoint_iff.mp hx
  have h := hmin z
  have heq (t : Fin n → ℝ) :
      φ t + ((dotProduct (t - (y - dual)) (t - (y - dual)) / 2 : ℝ) : EReal) =
        (φ t + ((dotProduct dual (t - y) + dotProduct (t - y) (t - y) / 2 : ℝ) : EReal)) +
          ((dotProduct dual dual / 2 : ℝ) : EReal) := by
    rw [first_quadratic_decomposition, EReal.coe_add, add_assoc]
  rw [heq x, heq z] at h
  exact (EReal.addLECancellable_coe (dotProduct dual dual / 2)).add_le_add_iff_right.mp h

/-- A proximal point at center `x + dual` minimizes the second block of the
unit-penalty consensus augmented objective. -/
theorem secondBlock_le_of_isProxPoint {n : ℕ} {φ : (Fin n → ℝ) → EReal}
    {y x dual : Fin n → ℝ} (hy : IsProxPoint φ (x + dual) y) (z : Fin n → ℝ) :
    φ y + ((dotProduct dual (x - y) + dotProduct (x - y) (x - y) / 2 : ℝ) : EReal) ≤
      φ z + ((dotProduct dual (x - z) + dotProduct (x - z) (x - z) / 2 : ℝ) : EReal) := by
  obtain ⟨_, _, hmin⟩ := isProxPoint_iff.mp hy
  have h := hmin z
  have heq (t : Fin n → ℝ) :
      φ t + ((dotProduct (t - (x + dual)) (t - (x + dual)) / 2 : ℝ) : EReal) =
        (φ t + ((dotProduct dual (x - t) + dotProduct (x - t) (x - t) / 2 : ℝ) : EReal)) +
          ((dotProduct dual dual / 2 : ℝ) : EReal) := by
    rw [second_quadratic_decomposition, EReal.coe_add, add_assoc]
  rw [heq y, heq z] at h
  exact (EReal.addLECancellable_coe (dotProduct dual dual / 2)).add_le_add_iff_right.mp h

end ADMM
