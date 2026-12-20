/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Set.Insert

/-!
# Blocking pairs for subgroups

A blocking pair consists of two distinct elements outside a subgroup `A`.
Multiplying any nonidentity element of `A` on the left and right by
independently chosen pair members or their inverses gives an element
outside `A`. The predicate `Subgroup.IsBlockingPair` packages this
condition with a constructor and lemmas for the two nonmembership facts.
-/

public section

universe u

set_option autoImplicit false

namespace Subgroup

variable {H : Type u} [Group H]

/-- `{x₁, x₂}` is a blocking pair for the subgroup `A ≤ H` if `x₁ ≠ x₂`,
neither `x₁` nor `x₂` belongs to `A`, and for every nontrivial `a ∈ A`, every choice of
`y, z ∈ {x₁, x₂}`, and all signs `ε, δ : ℤˣ`, the element
`y ^ (ε : ℤ) * a * z ^ (δ : ℤ)` does not belong to `A`. -/
structure IsBlockingPair (A : Subgroup H) (x₁ x₂ : H) : Prop where
  /-- The two displayed elements of a blocking pair are distinct. -/
  distinct : x₁ ≠ x₂
  /-- Every element of the displayed pair lies outside the subgroup. -/
  not_mem {x : H} (hx : x ∈ ({x₁, x₂} : Set H)) : x ∉ A
  /-- No signed sandwich `y^ε a z^δ` with nontrivial `a ∈ A`, `y, z ∈ {x₁, x₂}`, and
  signs `ε, δ : ℤˣ` returns to `A`. -/
  blocked {a y z : H} (ha : a ∈ A) (ha_ne_one : a ≠ 1)
      (hy : y ∈ ({x₁, x₂} : Set H)) (hz : z ∈ ({x₁, x₂} : Set H))
      (ε δ : ℤˣ) : y ^ (ε : ℤ) * a * z ^ (δ : ℤ) ∉ A

/-- Two distinct elements outside a subgroup form a blocking pair when every signed product
`y ^ (ε : ℤ) * a * z ^ (δ : ℤ)` with nonidentity `a ∈ A` and `y, z ∈ {x₁, x₂}` lies outside
`A`. -/
def IsBlockingPair.ofNotMem {A : Subgroup H} {x₁ x₂ : H}
    (distinct : x₁ ≠ x₂) (left_not_mem : x₁ ∉ A) (right_not_mem : x₂ ∉ A)
    (blocked : ∀ {a y z : H}, a ∈ A → a ≠ 1 →
      y ∈ ({x₁, x₂} : Set H) → z ∈ ({x₁, x₂} : Set H) →
      ∀ ε δ : ℤˣ, y ^ (ε : ℤ) * a * z ^ (δ : ℤ) ∉ A) :
    A.IsBlockingPair x₁ x₂ where
  distinct := distinct
  not_mem := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact left_not_mem
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact right_not_mem
  blocked := blocked

/-- The left entry of a blocking pair lies outside the subgroup. -/
theorem IsBlockingPair.left_not_mem
    {A : Subgroup H} {x₁ x₂ : H} (h : A.IsBlockingPair x₁ x₂) :
    x₁ ∉ A :=
  h.not_mem (Set.mem_insert x₁ {x₂})

/-- The right entry of a blocking pair lies outside the subgroup. -/
theorem IsBlockingPair.right_not_mem
    {A : Subgroup H} {x₁ x₂ : H} (h : A.IsBlockingPair x₁ x₂) :
    x₂ ∉ A :=
  h.not_mem (Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂))

end Subgroup
