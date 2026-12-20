/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fenchel conjugate of the negative logarithm

For `x ↦ -log x - c` on the positive ray, extended by positive infinity
elsewhere, the conjugate at a negative slope `s` is `-log (-s) - 1 + c`.
At nonnegative slopes the conjugate is positive infinity. The module also
gives the singleton-coordinate formula for `c = 1/2`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

namespace ERealConvex

/-- The scalar conjugate of `x ↦ -log x - c` on the positive ray, extended by top
elsewhere, is `-log(-s) - 1 + c` for negative slopes and top for nonnegative slopes. -/
theorem conjugate_negLog_sub_const (c s : ℝ) :
    conjugate_function_primal
        (fun x : ℝ => if 0 < x then ((-Real.log x - c : ℝ) : EReal) else ⊤) s =
      if s < 0 then ((-Real.log (-s) - 1 + c : ℝ) : EReal) else ⊤ := by
  rw [conjugate_function_primal_real_apply]
  change (⨆ x : ℝ, ((x * s : ℝ) : EReal) -
    (if 0 < x then ((-Real.log x - c : ℝ) : EReal) else ⊤)) = _
  by_cases hs : s < 0
  · rw [ite_eq_left hs]
    have hneg : 0 < -s := neg_pos.mpr hs
    refine le_antisymm (iSup_le fun x => ?_) ?_
    · by_cases hx : 0 < x
      · rw [ite_eq_left hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hlog := Real.log_le_sub_one_of_pos (mul_pos hneg hx)
        rw [Real.log_mul hneg.ne' hx.ne'] at hlog
        linarith
      · rw [ite_eq_right hx, EReal.sub_top]
        exact bot_le
    · apply le_iSup_of_le (1 / (-s))
      rw [ite_eq_left (one_div_pos.mpr hneg), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hmul : (1 / (-s)) * s = -1 := by
        field_simp [hs.ne]
      rw [hmul, one_div, Real.log_inv]
      linarith
  · rw [ite_eq_right hs]
    apply (EReal.eq_top_iff_forall_lt _).2
    intro μ
    let x := Real.exp (μ - c + 1)
    have hx : 0 < x := Real.exp_pos _
    apply lt_of_lt_of_le _ (le_iSup (fun x : ℝ => ((x * s : ℝ) : EReal) -
      (if 0 < x then ((-Real.log x - c : ℝ) : EReal) else ⊤)) x)
    rw [ite_eq_left hx, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hmul := mul_nonneg hx.le (le_of_not_gt hs)
    have hlog : Real.log x = μ - c + 1 := Real.log_exp _
    linarith

/-- The singleton-coordinate conjugate of `-log x - 1/2` on the positive ray,
extended by top, equals `-log(-s) - 1/2` at negative slopes and top elsewhere. -/
theorem fenchelConjugate_negLog_sub_half :
    ∀ xStar : Fin 1 → ℝ,
      fenchelConjugate
          (fun x : Fin 1 → ℝ =>
            if 0 < x 0 then ((-Real.log (x 0) - (1 / 2 : ℝ) : ℝ) : EReal) else ⊤)
          xStar =
        if xStar 0 < 0 then ((-Real.log (-xStar 0) - (1 / 2 : ℝ) : ℝ) : EReal) else ⊤ := by
  intro xStar
  let f : ℝ → EReal := fun x => if 0 < x then ((-Real.log x - (1 / 2 : ℝ) : ℝ) : EReal) else ⊤
  change fenchelConjugate (fun x : Fin 1 → ℝ => f (x 0)) xStar = _
  rw [fenchelConjugate_fin_one_eq_primal f, conjugate_negLog_sub_const (1 / 2) (xStar 0)]
  split_ifs
  · congr 1
    linarith
  · rfl

end ERealConvex
