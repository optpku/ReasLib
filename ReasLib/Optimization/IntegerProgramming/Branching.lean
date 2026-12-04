/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
-/

module

public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.LinearProgramming
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Branching on integer coordinates

The two children of a parent set impose a floor upper bound and a ceiling
lower bound on the selected integer coordinate. When the branching value is
fractional, the children are disjoint and together cover every mixed-integer
point in the parent. The file also describes children defined by finite systems
of added linear inequalities and formalizes inheritance of bounds for nodes
with one integer variable.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.2.
-/

public section

namespace MilpBranchAndBound

variable {n m : ℕ}

/-- The left branch child from a parent set adds the floor cut `x j ≤ ⌊f⌋`. -/
def leftChild
    (P : Set (MixedRealPoint n m))
    (j : Fin n)
    (f : ℝ) : Set (MixedRealPoint n m) :=
  P ∩ {xy | xy.1 j ≤ Int.floor f}

/-- Membership in a left child is parent membership together with its floor inequality. -/
@[simp] theorem mem_leftChild_iff
    {P : Set (MixedRealPoint n m)}
    {j : Fin n}
    {f : ℝ}
    {xy : MixedRealPoint n m} :
    xy ∈ leftChild P j f ↔ xy ∈ P ∧ xy.1 j ≤ Int.floor f :=
  Iff.rfl

/-- The right branch child from a parent set adds the ceiling cut `⌈f⌉ ≤ x j`. -/
def rightChild
    (P : Set (MixedRealPoint n m))
    (j : Fin n)
    (f : ℝ) : Set (MixedRealPoint n m) :=
  P ∩ {xy | Int.ceil f ≤ xy.1 j}

/-- Membership in a right child is parent membership together with its ceiling inequality. -/
@[simp] theorem mem_rightChild_iff
    {P : Set (MixedRealPoint n m)}
    {j : Fin n}
    {f : ℝ}
    {xy : MixedRealPoint n m} :
    xy ∈ rightChild P j f ↔ xy ∈ P ∧ Int.ceil f ≤ xy.1 j :=
  Iff.rfl

/-- The objective values attained by `mixed_linear_objective c h` on a left child. -/
@[expose] def leftChildObjectiveValues
    (P : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (j : Fin n)
    (f : ℝ) : Set ℝ :=
  mixed_linear_objective c h '' leftChild P j f

/-- Objective-value membership for a left child is characterized by a witnessing point. -/
theorem mem_leftChildObjectiveValues_iff
    {P : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {j : Fin n}
    {f : ℝ}
    {z : ℝ} :
    z ∈ leftChildObjectiveValues P c h j f ↔
      ∃ xy, xy ∈ P ∧ xy.1 j ≤ Int.floor f ∧ mixed_linear_objective c h xy = z := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    exact ⟨xy, (mem_leftChild_iff.mp hxy).1, (mem_leftChild_iff.mp hxy).2, rfl⟩
  · rintro ⟨xy, hP, hj, rfl⟩
    exact ⟨xy, (mem_leftChild_iff.mpr ⟨hP, hj⟩), rfl⟩

/-- The objective values attained by `mixed_linear_objective c h` on a right child. -/
@[expose] def rightChildObjectiveValues
    (P : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (j : Fin n)
    (f : ℝ) : Set ℝ :=
  mixed_linear_objective c h '' rightChild P j f

/-- Objective-value membership for a right child is characterized by a witnessing point. -/
theorem mem_rightChildObjectiveValues_iff
    {P : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {j : Fin n}
    {f : ℝ}
    {z : ℝ} :
    z ∈ rightChildObjectiveValues P c h j f ↔
      ∃ xy, xy ∈ P ∧ Int.ceil f ≤ xy.1 j ∧ mixed_linear_objective c h xy = z := by
  constructor
  · rintro ⟨xy, hxy, rfl⟩
    exact ⟨xy, (mem_rightChild_iff.mp hxy).1, (mem_rightChild_iff.mp hxy).2, rfl⟩
  · rintro ⟨xy, hP, hj, rfl⟩
    exact ⟨xy, (mem_rightChild_iff.mpr ⟨hP, hj⟩), rfl⟩

variable {p : ℕ}

/-- A child set is obtained from its parent by imposing a finite system of linear inequalities
on the concatenation of the two real coordinate blocks. -/
@[expose] def linearConstraintChild
    (node child : Set (MixedRealPoint n p)) : Prop :=
  ∃ q : ℕ,
    ∃ A : Matrix (Fin q) (Fin (n + p)) ℝ,
      ∃ b : Fin q → ℝ,
        child = node ∩ ((Fin.appendEquiv n p).symm '' primal_feasible_region A b)

/-- A child satisfies the linear-constraint relation exactly when a finite matrix and right-hand
side witness its equality with the parent intersected with the corresponding feasible region
in mixed coordinates. -/
theorem linearConstraintChild_iff
    (node child : Set (MixedRealPoint n p)) :
    linearConstraintChild node child ↔
      ∃ q : ℕ,
        ∃ A : Matrix (Fin q) (Fin (n + p)) ℝ,
          ∃ b : Fin q → ℝ,
            child = node ∩ ((Fin.appendEquiv n p).symm '' primal_feasible_region A b) := by
  exact Iff.rfl

/-- Every member of a list is a linear-constraint child of the same parent exactly when each
member has a finite matrix and right-hand side witnessing its added inequalities. -/
theorem forall_mem_linearConstraintChild_iff_exists
    (node : Set (MixedRealPoint n p))
    (children : List (Set (MixedRealPoint n p))) :
    (∀ child ∈ children, linearConstraintChild node child) ↔
      (∀ child ∈ children,
        ∃ q : ℕ,
          ∃ A : Matrix (Fin q) (Fin (n + p)) ℝ,
            ∃ b : Fin q → ℝ,
              child = node ∩ ((Fin.appendEquiv n p).symm '' primal_feasible_region A b)) := by
  constructor
  · intro hchild child hmem
    exact (linearConstraintChild_iff node child).1 (hchild child hmem)
  · intro hchild child hmem
    exact (linearConstraintChild_iff node child).2 (hchild child hmem)

namespace BranchFeasibleSet

/-! The floor and ceiling child sets provide the basic partition laws for
    mixed-integer branching. -/

/-- The two child sets are disjoint when the branching value has nonzero fractional part. -/
theorem disjoint_of_fract_ne_zero
    (S : Set (MixedRealPoint n m))
    (j : Fin n)
    (f : ℝ)
    (hf_frac : Int.fract f ≠ 0) :
    Disjoint (leftChild S j f) (rightChild S j f) := by
  refine Set.disjoint_left.2 ?_
  intro xy hxy_left hxy_right
  have hleft := (mem_leftChild_iff.mp hxy_left).2
  have hright := (mem_rightChild_iff.mp hxy_right).2
  have hceil_le_floor_real : (Int.ceil f : ℝ) ≤ Int.floor f :=
    le_trans hright hleft
  have hceil_le_floor : Int.ceil f ≤ Int.floor f := by
    exact_mod_cast hceil_le_floor_real
  have hfloor_lt_ceil : Int.floor f < Int.ceil f := by
    rw [(Int.ceil_eq_floor_add_one_iff_notMem f).2 ((Int.fract_ne_zero_iff).mp hf_frac)]
    exact Int.lt_add_one_iff.mpr le_rfl
  exact (not_lt_of_ge hceil_le_floor) hfloor_lt_ceil

/-- A mixed-integer point of `S` lies in at least one child at coordinate `j`. -/
theorem mem_union_of_mem_mixed_integer_lattice
    {S : Set (MixedRealPoint n m)}
    {j : Fin n}
    {f : ℝ}
    {xy : MixedRealPoint n m}
    (hxyS : xy ∈ S)
    (hxy_int : xy ∈ mixed_integer_lattice n m) :
    xy ∈ leftChild S j f ∨ xy ∈ rightChild S j f := by
  rcases mem_mixed_integer_lattice_exists_iff.mp hxy_int with ⟨z, hz⟩
  have hzj : xy.1 j = (z j : ℝ) := by
    simpa [Function.comp] using congrFun hz j
  by_cases hzle : z j ≤ Int.floor f
  · left
    rw [mem_leftChild_iff]
    refine ⟨hxyS, ?_⟩
    have hzle_real : ((z j : ℤ) : ℝ) ≤ Int.floor f := by
      exact_mod_cast hzle
    simpa [hzj] using hzle_real
  · right
    rw [mem_rightChild_iff]
    refine ⟨hxyS, ?_⟩
    have hfloor_lt_z : Int.floor f < z j := lt_of_not_ge hzle
    have hceil_le_z : Int.ceil f ≤ z j := by
      exact le_trans (Int.ceil_le_floor_add_one f) (Int.add_one_le_iff.mpr hfloor_lt_z)
    have hceil_le_z_real : (Int.ceil f : ℝ) ≤ (z j : ℝ) := by
      exact_mod_cast hceil_le_z
    simpa [hzj] using hceil_le_z_real

/-- If every point of `S` is mixed-integer, then `S` is contained in the union of its children. -/
theorem subset_union_of_subset_mixed_integer_lattice
    (S : Set (MixedRealPoint n m))
    (hS : S ⊆ mixed_integer_lattice n m)
    (j : Fin n)
    (f : ℝ) :
    S ⊆ leftChild S j f ∪ rightChild S j f := by
  intro xy hxy
  exact mem_union_of_mem_mixed_integer_lattice hxy (hS hxy)

/-- The left and right branch children have empty intersection when the branching value has nonzero fractional part. -/
theorem disjoint_inter_eq_empty_of_fract_ne_zero
    (S : Set (MixedRealPoint n m))
    (j : Fin n)
    (f : ℝ)
    (hf_frac : Int.fract f ≠ 0) :
    leftChild S j f ∩ rightChild S j f = (∅ : Set (MixedRealPoint n m)) :=
  Set.disjoint_iff_inter_eq_empty.mp
    (disjoint_of_fract_ne_zero S j f hf_frac)

/-- If every point of a set is mixed-integer, the union of its two branch children equals the set. -/
theorem union_eq_self_of_subset_mixed_integer_lattice
    (S : Set (MixedRealPoint n m))
    (hS : S ⊆ mixed_integer_lattice n m)
    (j : Fin n)
    (f : ℝ) :
    leftChild S j f ∪ rightChild S j f = S := by
  apply Set.Subset.antisymm
  · intro xy hxy
    rw [Set.mem_union] at hxy
    rcases hxy with hxy | hxy
    · exact (mem_leftChild_iff.mp hxy).1
    · exact (mem_rightChild_iff.mp hxy).1
  · exact subset_union_of_subset_mixed_integer_lattice S hS j f

end BranchFeasibleSet

end MilpBranchAndBound

end
