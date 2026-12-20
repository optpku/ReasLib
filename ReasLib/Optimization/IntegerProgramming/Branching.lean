/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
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

/-- A branch-and-bound node for a problem with one integer variable records optional lower and
upper integer bounds on that variable. -/
structure SingleIntegerBranchNode where
  lowerBound : Option ℤ
  upperBound : Option ℤ

namespace SingleIntegerBranchNode

/-- The root node has no branching bounds on the unique integer variable. -/
@[expose] def root : SingleIntegerBranchNode :=
  ⟨none, none⟩

/-- The node imposing the equality branch `z = t`. -/
@[expose] def fixed (t : ℤ) : SingleIntegerBranchNode :=
  ⟨some t, some t⟩

/-- The node imposing the split branch `z ≤ t`. -/
@[expose] def leftSplit (t : ℤ) : SingleIntegerBranchNode :=
  ⟨none, some t⟩

/-- The node imposing the split branch `t ≤ z`. -/
@[expose] def rightSplit (t : ℤ) : SingleIntegerBranchNode :=
  ⟨some t, none⟩

/-- The real value `x` is feasible for the node bounds when it satisfies the recorded lower and
upper integer restrictions. -/
@[expose] def Allows (N : SingleIntegerBranchNode) (x : ℝ) : Prop :=
  (match N.lowerBound with
    | some lb => (lb : ℝ) ≤ x
    | none => True) ∧
    (match N.upperBound with
      | some ub => x ≤ (ub : ℝ)
      | none => True)

/-- The left child created by variable branching at a fractional LP value `x` refines the
inherited interval by imposing the additional bound `z ≤ ⌊x⌋`. -/
@[expose] noncomputable def leftChild (N : SingleIntegerBranchNode) (x : ℝ) : SingleIntegerBranchNode :=
  ⟨N.lowerBound,
    some <| match N.upperBound with
      | some ub => min ub (Int.floor x)
      | none => Int.floor x⟩

/-- The right child created by variable branching at a fractional LP value `x` refines the
inherited interval by imposing the additional bound `⌈x⌉ ≤ z`. -/
@[expose] noncomputable def rightChild (N : SingleIntegerBranchNode) (x : ℝ) : SingleIntegerBranchNode :=
  ⟨some <| match N.lowerBound with
      | some lb => max lb (Int.ceil x)
      | none => Int.ceil x,
    N.upperBound⟩

/-- The unrestricted root node allows every real value. -/
@[simp] theorem allows_root (x : ℝ) : root.Allows x := by
  simp [root, Allows]

/-- The equality node for `t` allows exactly the real value `t`. -/
@[simp] theorem allows_fixed_iff (t : ℤ) (x : ℝ) : (fixed t).Allows x ↔ x = t := by
  constructor
  · rintro ⟨hl, hu⟩
    exact le_antisymm hu hl
  · intro hx
    simp [fixed, Allows, hx]

/-- The node with upper bound `t` allows exactly the values at most `t`. -/
@[simp] theorem allows_leftSplit_iff (t : ℤ) (x : ℝ) : (leftSplit t).Allows x ↔ x ≤ t := by
  simp [leftSplit, Allows]

/-- The node with lower bound `t` allows exactly the values at least `t`. -/
@[simp] theorem allows_rightSplit_iff (t : ℤ) (x : ℝ) : (rightSplit t).Allows x ↔ t ≤ x := by
  simp [rightSplit, Allows]

/-- The left child inherits the lower bound from its parent. -/
@[simp] theorem leftChild_lowerBound (N : SingleIntegerBranchNode) (x : ℝ) :
    (N.leftChild x).lowerBound = N.lowerBound :=
  rfl

/-- The upper bound of the left child is the floor cut tightened by any inherited upper bound. -/
@[simp] theorem leftChild_upperBound (N : SingleIntegerBranchNode) (x : ℝ) :
    (N.leftChild x).upperBound =
      some
        (match N.upperBound with
        | some ub => min ub (Int.floor x)
        | none => Int.floor x) :=
  rfl

/-- The lower bound of the right child is the ceiling cut tightened by any inherited lower bound. -/
@[simp] theorem rightChild_lowerBound (N : SingleIntegerBranchNode) (x : ℝ) :
    (N.rightChild x).lowerBound =
      some
        (match N.lowerBound with
        | some lb => max lb (Int.ceil x)
        | none => Int.ceil x) :=
  rfl

/-- The right child inherits the upper bound from its parent. -/
@[simp] theorem rightChild_upperBound (N : SingleIntegerBranchNode) (x : ℝ) :
    (N.rightChild x).upperBound = N.upperBound :=
  rfl

/-- A value is allowed in the left child exactly when the parent allows it and
it lies at or below the floor cut. -/
@[simp] theorem allows_leftChild_iff (N : SingleIntegerBranchNode) (x z : ℝ) :
    (N.leftChild x).Allows z ↔ N.Allows z ∧ z ≤ Int.floor x := by
  cases h : N.upperBound <;>
    simp [Allows, leftChild, h, and_assoc, and_left_comm, and_comm]

/-- A value is allowed in the right child exactly when the parent allows it and
it lies at or above the ceiling cut. -/
@[simp] theorem allows_rightChild_iff (N : SingleIntegerBranchNode) (x z : ℝ) :
    (N.rightChild x).Allows z ↔ N.Allows z ∧ Int.ceil x ≤ z := by
  cases h : N.lowerBound <;>
    simp [Allows, rightChild, h, and_assoc, and_left_comm, and_comm]

end SingleIntegerBranchNode

end
