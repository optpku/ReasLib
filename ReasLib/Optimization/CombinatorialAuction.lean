/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SetFamily

/-!
# Combinatorial auction winner determination

Each bid specifies a bundle of objects and a real value. Grouping bids
by object gives a set-packing formulation in which accepted bids are
selected by a binary vector and each object belongs to at most one
accepted bundle. The attainable auction values are the totals of the
selected bid values over feasible selections.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.14.
-/

public section

namespace CombinatorialAuction

variable {Bid Obj : Type*} [Fintype Bid] [DecidableEq Obj]

/-- The bids whose bundle contains a specified object. -/
def bidsForObject
    (bundles : Bid → Finset Obj)
    (i : Obj) :
    Finset Bid :=
  Finset.univ.filter (fun j ↦ i ∈ bundles j)

/-- Membership in the bids containing an object is equivalent to bundle membership. -/
theorem mem_bidsForObject_iff
    {bundles : Bid → Finset Obj}
    {i : Obj}
    {j : Bid} :
    j ∈ bidsForObject bundles i ↔ i ∈ bundles j := by
  simp [bidsForObject]

/-- The feasible accepted-bid vectors for a family of object bundles. -/
def feasibleSet
    (bundles : Bid → Finset Obj) :
    Set (Bid → ℤ) :=
  SetFamilyOptimization.packingFeasibleSet (bidsForObject bundles)

/-- The auction feasible set is the generic set-packing feasible set for its incidence family. -/
theorem feasibleSet_eq_packingFeasibleSet
    (bundles : Bid → Finset Obj) :
    feasibleSet bundles =
      SetFamilyOptimization.packingFeasibleSet (bidsForObject bundles) := by
  rfl

/-- Membership in the auction feasible set is binary feasibility together with the object packing
inequalities. -/
theorem mem_feasibleSet_iff
    {bundles : Bid → Finset Obj}
    {x : Bid → ℤ} :
    x ∈ feasibleSet bundles ↔
      (∀ j, x j = 0 ∨ x j = 1) ∧
        (∀ i, (bidsForObject bundles i).sum x ≤ 1) := by
  classical
  exact SetFamilyOptimization.mem_packingFeasibleSet_iff

/-- The attained objective values for an auction with the given bid values. -/
def objectiveValues
    (bundles : Bid → Finset Obj)
    (values : Bid → ℝ) :
    Set ℝ :=
  SetFamilyOptimization.packingObjectiveValues (bidsForObject bundles) values

/-- The auction attained-value set is the generic set-packing attained-value set. -/
theorem objectiveValues_eq_packingObjectiveValues
    (bundles : Bid → Finset Obj)
    (values : Bid → ℝ) :
    objectiveValues bundles values =
      SetFamilyOptimization.packingObjectiveValues (bidsForObject bundles) values := by
  rfl

/-- An attained auction value is exactly the objective of a feasible accepted-bid vector. -/
theorem mem_objectiveValues_iff
    {bundles : Bid → Finset Obj}
    {values : Bid → ℝ}
    {r : ℝ} :
    r ∈ objectiveValues bundles values ↔
      ∃ x : Bid → ℤ,
        x ∈ feasibleSet bundles ∧ SetFamilyOptimization.objective values x = r := by
  classical
  exact SetFamilyOptimization.mem_packingObjectiveValues_iff

end CombinatorialAuction
