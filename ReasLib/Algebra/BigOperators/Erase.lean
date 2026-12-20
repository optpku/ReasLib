/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Products with two indices erased

For a finite vector of nonzero real numbers, the product after removing two
distinct indices equals the full product divided by both removed coordinates.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 4. The identity
  is used in the ReasBook formalization of this section.
-/

public section

/-- For nonzero real coordinates, erasing two distinct indices divides the full
coordinate product by the corresponding factors in order. -/
lemma prod_erase_erase_eq_div {n : Nat} (x : Fin n → Real) (hx : ∀ i, x i ≠ 0) {i j : Fin n}
    (hj : j ∈ (Finset.univ.erase i)) :
    ((Finset.univ.erase i).erase j).prod (fun k => x k) =
      (Finset.univ.prod (fun k => x k)) / x i / x j := by
  rw [show (Finset.univ.prod fun k => x k) / x i =
      (Finset.univ.erase i).prod (fun k => x k) by
    exact (eq_div_iff (hx i)).mpr (Finset.prod_erase_mul _ _ (Finset.mem_univ i)) |>.symm]
  exact (eq_div_iff (hx j)).mpr (Finset.prod_erase_mul _ _ hj)
