/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Data.Sign.Defs
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

open SignType

section

variable {α : Type*} [Ring α] [LinearOrder α]

/-- The soft thresholding function with parameter `λ` is the map
`y ↦ (|y| - λ)⁺ * sign y`. -/
def soft_thresholding (lam : α) : α → α :=
  fun y ↦ (|y| - lam)⁺ * sign y

/-- Evaluating the soft-thresholding operator gives its defining positive-part/sign formula. -/
@[simp] theorem soft_thresholding_apply (lam y : α) :
    soft_thresholding lam y = (|y| - lam)⁺ * sign y := rfl

end

section

variable {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]

/-- For a nonnegative threshold, soft thresholding has the usual three-branch piecewise
presentation. -/
theorem soft_thresholding_eq_piecewise {lam : α} (hlam : 0 ≤ lam) (y : α) :
    soft_thresholding lam y =
      if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
  by_cases hly : lam ≤ y
  · have hy : 0 ≤ y := le_trans hlam hly
    by_cases hy0 : y = 0
    · have hlam0 : lam = 0 := le_antisymm (hy0 ▸ hly) hlam
      simp [soft_thresholding, hy0, hlam0]
    · have hyne : 0 ≠ y := by
        intro h0
        exact hy0 h0.symm
      have hypos : 0 < y := lt_of_le_of_ne hy hyne
      simp [soft_thresholding, hly, abs_of_nonneg hy, sign_pos hypos]
  · by_cases habs : |y| < lam
    · simp [soft_thresholding, hly, habs, posPart_of_nonpos (sub_nonpos.mpr habs.le)]
    · have hlamabs : lam ≤ |y| := le_of_not_gt habs
      have hyneg : y < 0 := by
        by_contra hy_nonneg
        exact hly (by simpa [abs_of_nonneg (le_of_not_gt hy_nonneg)] using hlamabs)
      have hyabs : |y| = -y := abs_of_neg hyneg
      have hneg : lam ≤ -y := by simpa [hyabs] using hlamabs
      calc
        soft_thresholding lam y = (-y - lam) * (-1 : α) := by
          simp [soft_thresholding, hyabs, sign_neg hyneg,
            posPart_of_nonneg (sub_nonneg.mpr hneg)]
        _ = -(-y - lam) := by simp
        _ = y + lam := by abel_nf
        _ = if lam ≤ y then y - lam else if |y| < lam then 0 else y + lam := by
          simp [hly, habs]

end

end
