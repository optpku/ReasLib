/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCover
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Shipment aggregation in capacitated facility location

Feasible nonnegative shipments meet every customer's demand and obey
facility capacities scaled by binary opening decisions. Summing the
shipments over customers gives a load at each facility. The opening
vector and these loads form a feasible single-node flow with the
original facility capacities and total customer demand as the flow
budget.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

public section

open scoped BigOperators

namespace CapacitatedFacilityLocation.Shipment

variable {m n : ℕ}

/-- Absolute shipments `y` are feasible for demand `d`, capacity `u`, and openings `x`
when row sums meet demand, column sums are bounded by capacity times opening, shipments
are nonnegative, and openings are binary. -/
@[expose] def Feasible
    (d : Fin m → ℝ) (u : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) : Prop :=
  (∀ i, ∑ j, y i j = d i) ∧
    (∀ j, ∑ i, y i j ≤ u j * x j) ∧
      (∀ i j, 0 ≤ y i j) ∧
        ∀ j, x j = 0 ∨ x j = 1

/-- Shipment feasibility is equivalent to demand balance, capacity bounds scaled by the
openings, nonnegative shipments, and binary openings. -/
theorem feasible_iff
    (d : Fin m → ℝ) (u : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ) :
    Feasible d u x y ↔
      (∀ i, ∑ j, y i j = d i) ∧
        (∀ j, ∑ i, y i j ≤ u j * x j) ∧
          (∀ i j, 0 ≤ y i j) ∧
            ∀ j, x j = 0 ∨ x j = 1 :=
  Iff.rfl

/-- The aggregated facility load `z_j = ∑_i y_{ij}` attached to a shipment matrix. -/
@[expose] def facilityLoad (y : Fin m → Fin n → ℝ) : Fin n → ℝ :=
  ∑ i, y i

/-- The load at facility `j` is the sum of its shipments over all customers. -/
theorem facilityLoad_apply
    (y : Fin m → Fin n → ℝ) (j : Fin n) :
    facilityLoad y j = ∑ i, y i j := by
  simp [facilityLoad]

/-- A feasible shipment matrix and its opening vector give a point of the single-node
flow set by aggregating shipments at each facility, with total customer demand as the budget
and the original facility capacities. -/
theorem facilityLoad_mem_singleNodeFlowSet
    (d : Fin m → ℝ) (u : Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → Fin n → ℝ)
    (hfeas : Feasible d u x y) :
    (x, facilityLoad y) ∈ single_node_flow_set u (∑ i, d i) := by
  rw [mem_single_node_flow_set_iff]
  rcases hfeas with ⟨hd, hu, hy_nonneg, hx_binary⟩
  refine ⟨hx_binary, ?_, ?_, ?_⟩
  · intro j
    simpa [facilityLoad] using
      (Finset.sum_nonneg fun i _ ↦ hy_nonneg i j : 0 ≤ ∑ i, y i j)
  · calc
      ∑ j, facilityLoad y j
        = ∑ j, ∑ i, y i j := by simp [facilityLoad]
      _ = ∑ i, ∑ j, y i j := by rw [Finset.sum_comm]
      _ = ∑ i, d i := by simp [hd]
      _ ≤ ∑ i, d i := le_rfl
  · intro j
    simpa [facilityLoad] using hu j

end CapacitatedFacilityLocation.Shipment
