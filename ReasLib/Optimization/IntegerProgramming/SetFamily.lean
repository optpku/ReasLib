/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Image

/-!
# Set packing, partitioning, and covering

A selection packs, partitions, or covers an indexed family of finite sets
when it meets each member in at most one, exactly one, or at least one
element, respectively. The corresponding binary feasible sets impose
these conditions as bounds or equalities on sums over the family members.
The module defines the weighted sum objective and its attainable values
for each feasible set.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.
-/

open scoped BigOperators

public section

namespace SetFamilyOptimization

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A selected finite set is a packing of a family when every family member intersects it in at most one point. -/
def IsPacking (family : ι → Finset κ) (s : Finset κ) : Prop :=
  ∀ i, (s ∩ family i).card ≤ 1

/-- The packing predicate is equivalent to its intersection-cardinality condition. -/
theorem isPacking_iff
    {family : ι → Finset κ} {s : Finset κ} :
    IsPacking family s ↔ ∀ i, (s ∩ family i).card ≤ 1 := by
  rfl

/-- A selected finite set is a partitioning of a family when every family member intersects it in exactly one point. -/
def IsPartitioning (family : ι → Finset κ) (s : Finset κ) : Prop :=
  ∀ i, (s ∩ family i).card = 1

/-- The partitioning predicate is equivalent to its intersection-cardinality condition. -/
theorem isPartitioning_iff
    {family : ι → Finset κ} {s : Finset κ} :
    IsPartitioning family s ↔ ∀ i, (s ∩ family i).card = 1 := by
  rfl

/-- A selected finite set is a covering of a family when every family member intersects it in at least one point. -/
def IsCovering (family : ι → Finset κ) (s : Finset κ) : Prop :=
  ∀ i, 1 ≤ (s ∩ family i).card

/-- The covering predicate is equivalent to its intersection-cardinality condition. -/
theorem isCovering_iff
    {family : ι → Finset κ} {s : Finset κ} :
    IsCovering family s ↔ ∀ i, 1 ≤ (s ∩ family i).card := by
  rfl

/-- The feasible `0,1` vectors for set packing over a finite family of finite subsets. -/
def packingFeasibleSet (family : ι → Finset κ) : Set (κ → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, (family i).sum x ≤ 1)}

/-- Membership in the set-packing feasible region is exactly the binary condition together with
all family-sum inequalities. -/
theorem mem_packingFeasibleSet_iff
    {family : ι → Finset κ} {x : κ → ℤ} :
    x ∈ packingFeasibleSet family ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, (family i).sum x ≤ 1) := Iff.rfl

/-- The feasible `0,1` vectors for set partitioning over a finite family of finite subsets. -/
def partitioningFeasibleSet (family : ι → Finset κ) : Set (κ → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, (family i).sum x = 1)}

/-- Membership in the set-partitioning feasible region is exactly the binary condition together
with all family-sum equalities. -/
theorem mem_partitioningFeasibleSet_iff
    {family : ι → Finset κ} {x : κ → ℤ} :
    x ∈ partitioningFeasibleSet family ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, (family i).sum x = 1) := Iff.rfl

/-- The feasible `0,1` vectors for set covering over a finite family of finite subsets. -/
def coveringFeasibleSet (family : ι → Finset κ) : Set (κ → ℤ) :=
  {x | (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, 1 ≤ (family i).sum x)}

/-- Membership in the set-covering feasible region is exactly the binary condition together with
all family-sum lower bounds. -/
theorem mem_coveringFeasibleSet_iff
    {family : ι → Finset κ} {x : κ → ℤ} :
    x ∈ coveringFeasibleSet family ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧ (∀ i, 1 ≤ (family i).sum x) := Iff.rfl

/-- The weighted linear objective on integer vectors over a finite index type. -/
def objective (w : κ → ℝ) (x : κ → ℤ) : ℝ :=
  Finset.univ.sum (fun j ↦ w j * (x j : ℝ))

/-- Unfolding equation for the weighted linear objective. -/
theorem objective_def
    (w : κ → ℝ) (x : κ → ℤ) :
    objective w x = Finset.univ.sum (fun j ↦ w j * (x j : ℝ)) := by
  simp [objective]

/-- The objective values attained by feasible set-packing solutions. -/
def packingObjectiveValues (family : ι → Finset κ) (w : κ → ℝ) : Set ℝ :=
  objective w '' packingFeasibleSet family

/-- Membership in the attained set-packing objective values is characterized by a feasible
solution attaining the displayed value. -/
theorem mem_packingObjectiveValues_iff
    {family : ι → Finset κ} {w : κ → ℝ} {z : ℝ} :
    z ∈ packingObjectiveValues family w ↔
      ∃ x : κ → ℤ, x ∈ packingFeasibleSet family ∧ objective w x = z := Iff.rfl

/-- The objective values attained by feasible set-partitioning solutions. -/
def partitioningObjectiveValues (family : ι → Finset κ) (w : κ → ℝ) : Set ℝ :=
  objective w '' partitioningFeasibleSet family

/-- Membership in the attained set-partitioning objective values is characterized by a feasible
solution attaining the displayed value. -/
theorem mem_partitioningObjectiveValues_iff
    {family : ι → Finset κ} {w : κ → ℝ} {z : ℝ} :
    z ∈ partitioningObjectiveValues family w ↔
      ∃ x : κ → ℤ, x ∈ partitioningFeasibleSet family ∧ objective w x = z := Iff.rfl

/-- The objective values attained by feasible set-covering solutions. -/
def coveringObjectiveValues (family : ι → Finset κ) (w : κ → ℝ) : Set ℝ :=
  objective w '' coveringFeasibleSet family

/-- Membership in the attained set-covering objective values is characterized by a feasible
solution attaining the displayed value. -/
theorem mem_coveringObjectiveValues_iff
    {family : ι → Finset κ} {w : κ → ℝ} {z : ℝ} :
    z ∈ coveringObjectiveValues family w ↔
      ∃ x : κ → ℤ, x ∈ coveringFeasibleSet family ∧ objective w x = z := Iff.rfl

end SetFamilyOptimization
