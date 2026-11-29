module

public import Mathlib.Algebra.Ring.Action.Pointwise.Set

open scoped Pointwise

/-- Pointwise negation of a set in a module is scalar multiplication by `-1`. -/
public theorem Set.neg_eq_neg_one_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (C : Set E) : -C = (-1 : R) • C := by
  simpa only [one_smul] using (Set.neg_smul_set (1 : R) C).symm
