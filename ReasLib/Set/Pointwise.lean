/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Pointwise operations on sets

The Minkowski sum and pointwise difference of two sets consist of all sums
and differences of pairs of their elements, respectively. Scaling a singleton
by a set of real scalars gives the corresponding multiples of its sole element.
Preimages under an additive equivalence commute with finite Minkowski sums.
-/

open scoped Pointwise

public section

namespace ReasLib

universe u

section Additive

variable {X : Type u} [AddCommGroup X]

/-- Pointwise addition of two subsets of an additive commutative group is the set of all
pairwise sums. -/
theorem pointwise_add_eq_setOf_add (C D : Set X) :
    C + D = {x | ∃ c ∈ C, ∃ d ∈ D, c + d = x} := by
  ext x
  simp [Set.mem_add]

/-- Pointwise subtraction of two subsets of an additive commutative group is the set of all
pairwise differences. -/
theorem pointwise_sub_eq_setOf_sub (C D : Set X) :
    C - D = {x | ∃ c ∈ C, ∃ d ∈ D, c - d = x} := by
  ext x
  simp [Set.mem_sub]

end Additive

section Module

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- Scalar multiplication of a singleton subset by a set of scalars is the set of all scalar
multiples of the chosen vector. -/
theorem set_smul_singleton_eq_setOf_smul (Λ : Set ℝ) (z : X) :
    Λ • ({z} : Set X) = {x | ∃ r ∈ Λ, r • z = x} := by
  ext x
  simp

end Module

end ReasLib

open scoped BigOperators

/-- The preimage under an additive equivalence of a finite Minkowski sum is the
finite Minkowski sum of the preimages. -/
theorem AddEquiv.preimage_finsetSum {α β ι : Type*}
    [AddCommMonoid α] [AddCommMonoid β]
    (e : α ≃+ β) (s : Finset ι) (A : ι → Set β) :
    e ⁻¹' (∑ i ∈ s, A i) = ∑ i ∈ s, e ⁻¹' A i := by
  calc
    e ⁻¹' (∑ i ∈ s, A i) = e.symm '' (∑ i ∈ s, A i) :=
      (e.toEquiv.image_symm_eq_preimage _).symm
    _ = ∑ i ∈ s, e.symm '' A i := Set.image_finsetSum e.symm s A
    _ = ∑ i ∈ s, e ⁻¹' A i :=
      Finset.sum_congr rfl (fun i _ => e.toEquiv.image_symm_eq_preimage (A i))
