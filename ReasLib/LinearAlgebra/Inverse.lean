/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Inverses of bijective linear maps

A bijective linear map between semimodules has a linear inverse satisfying both
pointwise inverse identities. The inverse comes from the inverse of the linear
equivalence associated with the original map.

## References

* Terence Tao, *Analysis II*, Section 6.7.
-/

public section

/-- A bijective linear map between semimodules has a linear inverse satisfying both
pointwise inverse equations. -/
theorem LinearMap.exists_inverse_of_bijective
    {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N]
    (T : M →ₗ[R] N) (hT : Function.Bijective T) :
    ∃ Tinv : N →ₗ[R] M, (∀ x, Tinv (T x) = x) ∧ ∀ y, T (Tinv y) = y := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective T hT
  refine ⟨e.symm.toLinearMap, ?_⟩
  constructor
  · intro x
    change e.symm (e x) = x
    simpa using e.symm_apply_apply x
  · intro y
    change e (e.symm y) = y
    simpa using e.apply_symm_apply y
