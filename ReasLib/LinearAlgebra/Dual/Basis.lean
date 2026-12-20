/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu,
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Duality pairing in basis coordinates

For a module over a commutative semiring with a finite basis, evaluating a linear
functional on a vector is the dot product of the functional's values on the basis
vectors with the coordinates of the vector.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Section 4.2.
-/

open Module
open scoped Matrix

universe u v

variable {R : Type v} {ι : Type*} {E : Type u}
variable [CommSemiring R] [Fintype ι] [AddCommMonoid E] [Module R E]

/-- In basis coordinates, the canonical module duality pairing is the dot product
of the dual functional's basis evaluations with the vector's coordinates. -/
public theorem Module.dualPairing_eq_basis_dotProduct
    (B : Basis ι R E) (s : Dual R E) (x : E) :
    (LinearMap.id : Dual R E →ₗ[R] Dual R E) s x = (fun i ↦ s (B i)) ⬝ᵥ B.equivFun x := by
  classical
  change s x = _
  calc
    s x = s (∑ i : ι, B.equivFun x i • B i) := by
      exact congrArg s (B.sum_equivFun x).symm
    _ = ∑ i : ι, s (B i) * B.equivFun x i := by
      simp_rw [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = (fun i ↦ s (B i)) ⬝ᵥ B.equivFun x := by
      simp [dotProduct]
