/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.Analysis.Real.Sqrt

/-!
# Fenchel conjugate of the negative semicircle

The function `x ↦ -√(a² - x²)` on `[-a, a]`, extended by positive infinity elsewhere,
has Fenchel conjugate `s ↦ a * √(1 + s²)` for `a ≥ 0`. The proof evaluates the
supremum of the pairing difference by bounding it on the interval and producing
a point of equality.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

public section

open scoped Matrix

namespace ERealConvex

/-- The Fenchel objective of the negative semicircle in one coordinate is
`x * s + √(a² - x²)` on `|x| ≤ a` and bottom off that interval. -/
theorem semicircleObjective_apply (a : ℝ) (x xStar : Fin 1 → ℝ) :
    (((x ⬝ᵥ xStar : ℝ) : EReal) -
        (if |x 0| ≤ a then ((-Real.sqrt (a ^ 2 - (x 0) ^ 2) : ℝ) : EReal) else ⊤)) =
      if |x 0| ≤ a then
        ((x 0 * xStar 0 + Real.sqrt (a ^ 2 - (x 0) ^ 2) : ℝ) : EReal)
      else ⊥ := by
  by_cases hx : |x 0| ≤ a
  · have hdot : x ⬝ᵥ xStar = x 0 * xStar 0 := by
      simp only [dotProduct, Fin.sum_univ_one]
    rw [ite_eq_left hx, ite_eq_left hx, hdot, ← EReal.coe_sub, sub_neg_eq_add]
  · rw [ite_eq_right hx, ite_eq_right hx, EReal.sub_top]

/-- The Fenchel conjugate of the negative semicircle of radius `a ≥ 0`, extended
by top outside its closed interval, is `a * √(1 + s²)` at every dual slope `s`. -/
theorem fenchelConjugate_negSemicircle (a : ℝ) (ha : 0 ≤ a) :
    ∀ xStar : Fin 1 → ℝ,
      fenchelConjugate
          (fun x : Fin 1 → ℝ =>
            if |x 0| ≤ a then ((-Real.sqrt (a ^ 2 - (x 0) ^ 2) : ℝ) : EReal) else ⊤)
          xStar =
        ((a * Real.sqrt (1 + (xStar 0) ^ 2) : ℝ) : EReal) := by
  intro xStar
  change (⨆ x : Fin 1 → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) -
    (if |x 0| ≤ a then ((-Real.sqrt (a ^ 2 - (x 0) ^ 2) : ℝ) : EReal) else ⊤)) = _
  refine le_antisymm (iSup_le fun x => ?_) ?_
  · rw [semicircleObjective_apply]
    split_ifs with hx
    · exact EReal.coe_le_coe (Real.semicircleObjective_le ha hx)
    · exact bot_le
  · obtain ⟨x0, hx0, hvalue⟩ := Real.exists_semicircleObjective_eq a (xStar 0) ha
    let x : Fin 1 → ℝ := fun _ => x0
    have hx : |x 0| ≤ a := hx0
    apply le_iSup_of_le x
    rw [semicircleObjective_apply, ite_eq_left hx]
    change _ ≤ ((x0 * xStar 0 + Real.sqrt (a ^ 2 - x0 ^ 2) : ℝ) : EReal)
    rw [hvalue]

end ERealConvex
