/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
public import ReasLib.Optimization.IntegerProgramming.LiftProject.SubsetRank

/-!
# Lovász–Schrijver bounds for selected binary coordinates

For a convex set whose first coordinates lie in the unit box, each linear
Lovász–Schrijver iterate is contained in the corresponding prefix
lift-and-project closure. For a polyhedron, after as many iterations as there
are coordinates in a selected subset of the prefix, the iterate lies in the
convex hull of the original points that are binary on that subset.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.6.
-/

public section

open Function

namespace LovaszSchrijver

/-- If a convex set lies in the unit box on its first `p` coordinates, every linear
Lovász–Schrijver iterate lies in the corresponding prefix lift-and-project closure. -/
theorem iterate_subset_kth_lift_project_closure
    {d p : ℕ}
    (hp : p ≤ d)
    (P : Set (Fin d → ℝ))
    (hP_convex : Convex ℝ P)
    (hP_subset : P ⊆ prefix_unit_box hp) :
    ∀ k : ℕ,
      (lovasz_schrijver_N^[k]) P ⊆ kth_lift_project_closure hp P k
  | 0 => by
      -- Both zeroth iterates are the original set.
      intro x hx
      simpa [kth_lift_project_closure_zero] using hx
  | k + 1 => by
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rw [kth_lift_project_closure_succ, mem_prefix_lift_project_closure_iff]
      intro j
      have hcurrent_subset : (lovasz_schrijver_N^[k]) P ⊆ P :=
        lovasz_schrijver_iterate_subset_self P hP_convex k
      have hcurrent_bounds :
          ∀ y ∈ (lovasz_schrijver_N^[k]) P,
            0 ≤ y (Fin.castLE hp j) ∧ y (Fin.castLE hp j) ≤ 1 := by
        intro y hy
        have hyBox := hP_subset (hcurrent_subset hy)
        exact (mem_prefix_unit_box_iff hp y).mp hyBox j
      have hxCoordinate :
          x ∈ coordinate_lift_project_hull ((lovasz_schrijver_N^[k]) P)
            (Fin.castLE hp j) :=
        subset_coordinate_lift_project_hull
          ((lovasz_schrijver_N^[k]) P) (Fin.castLE hp j) hcurrent_bounds hx
      -- The induction inclusion transports each coordinate hull to the closure at stage `k`.
      exact coordinate_lift_project_hull_mono
        (iterate_subset_kth_lift_project_closure hp P hP_convex hP_subset k)
        (Fin.castLE hp j) hxCoordinate

/-- For a polyhedron in the prefix unit box, the `t`th linear Lovász–Schrijver
iterate lies in the convex hull of its points that are binary on any selection
`I` of prefix coordinates with `I.card ≤ t`. -/
theorem iterate_subset_convexHull_binary_prefix_points_on_subset
    {d p : ℕ}
    (hp : p ≤ d)
    (P : Set (Fin d → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box hp)
    (t : ℕ)
    (I : Finset (Fin p))
    (hI : I.card ≤ t) :
    (lovasz_schrijver_N^[t]) P ⊆ convexHull ℝ (binary_prefix_points_on_subset hp P I) := by
  have hI_le_p : I.card ≤ p := by
    simpa using Finset.card_le_card (Finset.subset_univ I)
  have hP_convex : Convex ℝ P := hP_polyhedron.convex
  -- Descend to round `I.card`, then compare that iterate with the prefix closure.
  have hdescend : (lovasz_schrijver_N^[t]) P ⊆ (lovasz_schrijver_N^[I.card]) P :=
    lovasz_schrijver_iterates_antitone P hP_convex hI
  have hclosure : (lovasz_schrijver_N^[I.card]) P ⊆ kth_lift_project_closure hp P I.card :=
    iterate_subset_kth_lift_project_closure hp P hP_convex hP_subset I.card
  have hfactor : kth_lift_project_closure hp P I.card ⊆
      convexHull ℝ (binary_prefix_points_on_subset hp P I) := by
    intro x hx
    have hxFactors :=
      kth_lift_project_closure_subset_iInter_convexHull_binary_on_k_subsets
        hp P hP_polyhedron hP_subset I.card hI_le_p hx
    simp only [Set.mem_iInter] at hxFactors
    exact hxFactors ⟨I, rfl⟩
  exact hdescend.trans (hclosure.trans hfactor)

end LovaszSchrijver
