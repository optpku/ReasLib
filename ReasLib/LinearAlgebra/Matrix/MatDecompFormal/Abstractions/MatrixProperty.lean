/-
Copyright (c) 2026 Wanli Ma, Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Wanli Ma, Zichen Wang
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.Algebra.Group.Submonoid.Units
import Mathlib.Data.Matrix.Basic

/-!
# Abstract Matrix Properties

`MatrixGroup` describes predicates whose square matrices form a group under multiplication,
such as permutation matrices and orthogonal matrices. These predicates give subgroups of matrix
units, and the underlying matrices of any such subgroup satisfy the same group laws.
-/

namespace MatDecompFormal.Abstractions

open Matrix

/--
`MatrixGroup P` is a typeclass asserting that square matrices satisfying property `P`
form a group under matrix multiplication.
-/
class MatrixGroup {ι R} [Fintype ι] [DecidableEq ι] [Semiring R] (P : Matrix ι ι R → Prop) where
  /--
  Multiplicative closure: multiplying two matrices satisfying property P still
  yields a matrix satisfying P.
  -/
  mul_closed : ∀ {A B}, P A → P B → P (A * B)
  /-- The identity element belongs to this set. -/
  one_mem : P 1
  /-- Inverse closure by witness: every matrix satisfying P has a two-sided inverse satisfying P. -/
  inv_closed : ∀ {A}, P A → ∃ B, P B ∧ A * B = 1 ∧ B * A = 1
  /-- Invertibility: matrices satisfying P are invertible, i.e. units in the matrix monoid. -/
  invertible : ∀ {A}, P A → IsUnit A

namespace MatrixGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- A predicate satisfying the matrix group laws determines a subgroup of the matrix units. -/
def toSubgroup (P : Matrix ι ι R → Prop) [MatrixGroup P] : Subgroup (Matrix ι ι R)ˣ :=
  Submonoid.units
    { carrier := P
      one_mem' := MatrixGroup.one_mem (P := P)
      mul_mem' := MatrixGroup.mul_closed (P := P) }

/-- A matrix unit belongs to the subgroup of a matrix group predicate exactly when its underlying
matrix satisfies that predicate. -/
theorem mem_toSubgroup (P : Matrix ι ι R → Prop) [MatrixGroup P] (u : (Matrix ι ι R)ˣ) :
    u ∈ toSubgroup P ↔ P (u : Matrix ι ι R) := by
  rw [toSubgroup, Submonoid.mem_units_iff]
  change (P (u : Matrix ι ι R) ∧ P (↑(u⁻¹) : Matrix ι ι R)) ↔ P (u : Matrix ι ι R)
  refine ⟨And.left, fun hu => ⟨hu, ?_⟩⟩
  obtain ⟨B, hB, hmul, hinv⟩ := MatrixGroup.inv_closed hu
  let v : (Matrix ι ι R)ˣ := ⟨↑u, B, hmul, hinv⟩
  have hv : v = u := Units.ext rfl
  rw [← hv]
  exact hB

/-- The underlying matrices of a subgroup of matrix units satisfy the matrix group laws. -/
instance ofSubgroup (H : Subgroup (Matrix ι ι R)ˣ) :
    MatrixGroup (fun A : Matrix ι ι R => A ∈ H.ofUnits) where
  mul_closed := H.ofUnits.mul_mem
  one_mem := H.ofUnits.one_mem
  inv_closed := by
    intro A hA
    obtain ⟨u, hu, rfl⟩ := (H.mem_ofUnits_iff A).mp hA
    exact ⟨↑(u⁻¹), H.mem_ofUnits (H.inv_mem hu) rfl, u.mul_inv, u.inv_mul⟩
  invertible := H.isUnit_of_mem_ofUnits

end MatrixGroup

end MatDecompFormal.Abstractions
