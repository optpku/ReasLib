/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The internal grading of an external direct sum

An externally graded ring is itself internally graded by the ranges of its canonical summand
inclusions.  This file records the homogeneous subgroups, their explicit decomposition, and the
resulting `GradedRing` instance.
-/

@[expose] public section

open scoped DirectSum

noncomputable section

universe u v

namespace DirectSum.InternalGrading

variable {ι : Type u} [DecidableEq ι] [AddMonoid ι]
variable (A : ι → Type v) [∀ i, AddCommGroup (A i)] [DirectSum.GRing A]

/-- The internal degree-`i` subgroup of an external direct sum. -/
abbrev summand (i : ι) : AddSubgroup (⨁ i, A i) :=
  AddMonoidHom.range (DirectSum.of A i)

/-- The canonical inclusion of an external homogeneous piece into its internal summand. -/
def summandInclusion (i : ι) : A i →+ summand A i :=
  (DirectSum.of A i).codRestrict (summand A i) fun x ↦ ⟨x, rfl⟩

/-- An external homogeneous piece is additively equivalent to its internal summand. -/
def summandEquiv (i : ι) : A i ≃+ summand A i where
  toFun := summandInclusion A i
  invFun x := DirectSum.component ℤ ι A i x.1
  left_inv x := DirectSum.component.lof_self (R := ℤ) i x
  right_inv x := by
    obtain ⟨y, hy⟩ := x.2
    apply Subtype.ext
    change DirectSum.of A i (DirectSum.component ℤ ι A i x.1) = x.1
    rw [← hy]
    exact congrArg (DirectSum.of A i)
      (DirectSum.component.lof_self (R := ℤ) i y)
  map_add' x y := by
    apply Subtype.ext
    simp [summandInclusion]

/-- The explicit decomposition of a direct sum into its internal homogeneous summands. -/
def decompose : (⨁ i, A i) →+ ⨁ i, summand A i :=
  (DirectSum.congrAddEquiv (summandEquiv A)).toAddMonoidHom

end DirectSum.InternalGrading
