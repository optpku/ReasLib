/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.MeanInequalitiesPow

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Real powers of norms

Taking a real power `p > 1` of the norm gives a strictly convex function
on a strictly convex real normed space. In a seminormed additive group,
for `p ≥ 1` the powered norm of a sum is bounded by `2 ^ (p - 1)` times
the sum of the powered norms.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory
  in Hilbert Spaces*, Chapter 8.
-/

public section

universe u

section StrictConvex

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [StrictConvexSpace ℝ H]

/-- For a real exponent `p > 1`, the function `x ↦ ‖x‖ ^ p` is strictly convex on the
whole of a strictly convex real normed space. -/
theorem strictConvexOn_norm_rpow (p : ℝ) (hp : 1 < p) :
    StrictConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  by_cases hnorm : ‖x‖ = ‖y‖
  · have hlt_norm : ‖a • x + b • y‖ < ‖x‖ :=
      norm_combo_lt_of_ne le_rfl hnorm.ge hxy ha hb hab
    calc
      ‖a • x + b • y‖ ^ p < ‖x‖ ^ p :=
        Real.rpow_lt_rpow (norm_nonneg _) hlt_norm (lt_trans zero_lt_one hp)
      _ = a • (‖x‖ ^ p) + b • (‖y‖ ^ p) := by
        rw [hnorm, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  · have hle_norm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      simpa only [smul_eq_mul] using
        convexOn_univ_norm.2 (x := x) (y := y) (Set.mem_univ x) (Set.mem_univ y)
          ha.le hb.le hab
    have hlt_rpow : (a * ‖x‖ + b * ‖y‖) ^ p < a * ‖x‖ ^ p + b * ‖y‖ ^ p := by
      simpa only [smul_eq_mul] using
        (strictConvexOn_rpow hp).2 (Set.mem_Ici.mpr (norm_nonneg x))
          (Set.mem_Ici.mpr (norm_nonneg y)) hnorm ha hb hab
    exact lt_of_le_of_lt
      (Real.rpow_le_rpow (norm_nonneg _) hle_norm (le_of_lt (lt_trans zero_lt_one hp)))
      (by simpa only [smul_eq_mul] using hlt_rpow)

end StrictConvex

section NormInequality

variable {E : Type u} [SeminormedAddCommGroup E]

/-- In a seminormed additive commutative group, for a real exponent `p ≥ 1`,
the norm of a sum satisfies `‖x + y‖ ^ p ≤ 2 ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p)`. -/
theorem norm_add_rpow_le_two_rpow_sub_one_mul_add_rpow (p : ℝ) (hp : 1 ≤ p) (x y : E) :
    ‖x + y‖ ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have h_triangle : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h_rpow : ‖x + y‖ ^ p ≤ (‖x‖ + ‖y‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) h_triangle (zero_le_one.trans hp)
  have h_mean : (‖x‖ + ‖y‖) ^ p ≤ (2 : ℝ) ^ (p - 1) * (‖x‖ ^ p + ‖y‖ ^ p) := by
    simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_two, coe_nnnorm] using
      NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖₊ ‖y‖₊ hp)
  exact h_rpow.trans h_mean

end NormInequality

end
