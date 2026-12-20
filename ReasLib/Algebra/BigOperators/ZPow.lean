/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Basic

/-! # Products of integral powers with a common nonzero base -/

public section

/-- A nonzero base allows negative exponents and cancellation in the sum. -/
theorem Finset.zpow_sum₀ {ι K : Type*} [CommGroupWithZero K] {s : K} (hs : s ≠ 0)
    (t : Finset ι) (f : ι → ℤ) :
    s ^ ∑ i ∈ t, f i = ∏ i ∈ t, s ^ f i := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih => simp [ha, zpow_add₀ hs, ih]

end
