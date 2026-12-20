/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Finite nearest-point projection

In a pseudometric space, a nonempty finset admits a nearest-point projection.
The selected point belongs to the finset and minimizes distance to the input.
-/

@[expose] public section

noncomputable section

variable {A : Type*} [PseudoMetricSpace A]

/-- Choose a member of the nonempty finset `t` that minimizes distance to `x`. -/
def nearestInFinset (t : Finset A) (ht : t.Nonempty) (x : A) : A :=
  Classical.choose (Finset.exists_mem_eq_inf' ht (fun y => dist x y))

/-- The nearest point selected from `t` belongs to `t`. -/
lemma nearestInFinset_mem (t : Finset A) (ht : t.Nonempty) (x : A) :
    nearestInFinset t ht x ∈ t := by
  unfold nearestInFinset
  exact (Classical.choose_spec (Finset.exists_mem_eq_inf' ht (fun y => dist x y))).1

/-- The distance from `x` to its selected nearest point is at most its distance to any
member of `t`. -/
lemma dist_nearestInFinset_le (t : Finset A) (ht : t.Nonempty) (x : A) (y : A) (hy : y ∈ t) :
    dist x (nearestInFinset t ht x) ≤ dist x y := by
  unfold nearestInFinset
  have hspec := Classical.choose_spec (Finset.exists_mem_eq_inf' ht (fun y => dist x y))
  rw [← hspec.2]
  exact Finset.inf'_le _ hy

/-- A member `x` of `t` has zero distance to its selected nearest point in `t`. -/
lemma dist_nearestInFinset_eq_zero_of_mem (t : Finset A) (ht : t.Nonempty) (x : A) (hx : x ∈ t) :
    dist x (nearestInFinset t ht x) = 0 :=
  le_antisymm (by simpa only [dist_self] using dist_nearestInFinset_le t ht x x hx) dist_nonneg
