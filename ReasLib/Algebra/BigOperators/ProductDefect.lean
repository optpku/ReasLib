/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Weighted sum bounds for multiset products

A product of real factors in `[0, 1]` controls a weighted sum of errors under
pointwise bounds by one minus the square of each factor.
-/

public section

namespace Multiset

/-- If each factor `r x` lies in `[0, 1]` and each weighted error `r x * d x`
is at most `1 - (r x)^2`, then the product of the factors times the sum of the
errors is at most one minus the square of the product. -/
theorem prod_mul_sum_map_le_one_sub_prod_sq {α : Type*} (s : Multiset α) (r d : α → ℝ)
    (hr0 : ∀ x ∈ s, 0 ≤ r x) (hr1 : ∀ x ∈ s, r x ≤ 1)
    (hd : ∀ x ∈ s, r x * d x ≤ 1 - (r x) ^ 2) :
    (s.map r).prod * (s.map d).sum ≤ 1 - ((s.map r).prod) ^ 2 := by
  revert hr0 hr1 hd
  induction s using Multiset.induction_on with
  | empty => intro _ _ _; simp
  | cons x t ih =>
    intro hr0 hr1 hd
    have hx0 : 0 ≤ r x := hr0 x (mem_cons_self x t)
    have hx1 : r x ≤ 1 := hr1 x (mem_cons_self x t)
    have ht0 : ∀ y ∈ t, 0 ≤ r y := fun y hy => hr0 y (mem_cons_of_mem hy)
    have ht1 : ∀ y ∈ t, r y ≤ 1 := fun y hy => hr1 y (mem_cons_of_mem hy)
    have hP0 : 0 ≤ (t.map r).prod := Multiset.prod_map_nonneg ht0
    have hP1 : (t.map r).prod ≤ 1 := by
      simpa only [Multiset.prod_map_one] using
        Multiset.prod_map_le_prod_map₀ r (fun _ => 1) ht0 ht1
    have hstep1 := mul_le_mul_of_nonneg_left (hd x (mem_cons_self x t)) hP0
    have hstep2 := mul_le_mul_of_nonneg_left (ih ht0 ht1 (fun y hy => hd y (mem_cons_of_mem hy))) hx0
    have hxP : r x * (t.map r).prod ≤ 1 :=
      (mul_le_mul_of_nonneg_right hx1 hP0).trans (by simpa only [one_mul] using hP1)
    have hfac : 0 ≤ (1 - r x) * (1 - (t.map r).prod) * (1 - r x * (t.map r).prod) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hP1)) (sub_nonneg.mpr hxP)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    -- The gap after the two inductive estimates factors as (1 - r) (1 - P) (1 - rP).
    nlinarith only [hstep1, hstep2, hfac]

end Multiset
