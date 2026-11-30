module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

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
