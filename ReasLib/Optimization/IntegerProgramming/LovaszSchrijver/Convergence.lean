/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.LiftProject
public import ReasLib.Optimization.IntegerProgramming.SequentialConvexification

/-!
# Finite convergence of the Lovász–Schrijver operator

For a polyhedron in the `n`-dimensional unit cube, `n` applications of the
linear Lovász–Schrijver operator give the convex hull of its binary points.
The iterates form a descending chain containing that hull. Comparing each
iterate with the corresponding stage of sequential convexification gives the
reverse inclusion at the final stage.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.3.
-/

public section

open Function
open scoped LovaszSchrijverNotation

namespace LovaszSchrijver

variable {n : ℕ}

/-- For a polyhedron `P`, the Lovász-Schrijver iterates form a descending
chain `P ⊇ N(P) ⊇ N(N(P)) ⊇ ⋯`; equivalently,
`(lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P` for every `t`. -/
theorem iterates_descend_of_is_polyhedron
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (t : ℕ) :
    (lovasz_schrijver_N^[t + 1]) P ⊆ (lovasz_schrijver_N^[t]) P :=
  lovasz_schrijver_iterates_descend P hP_polyhedron.convex t

private theorem convexHull_zero_one_points_subset_lovasz_schrijver_iterate
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P) :
    ∀ t : ℕ,
      convexHull ℝ (zero_one_points (Nat.le_refl n) P) ⊆ (lovasz_schrijver_N^[t]) P
  | 0 => by
      have hP_convex : Convex ℝ P := hP_polyhedron.convex
      refine convexHull_min ?_ hP_convex
      intro x hx
      exact (mem_zero_one_points_iff (Nat.le_refl n) P x).1 hx |>.1
  | t + 1 => by
      let S := zero_one_points (Nat.le_refl n) P
      calc
        convexHull ℝ S ⊆
            convexHull ℝ (zero_one_points (Nat.le_refl n) ((lovasz_schrijver_N^[t]) P)) := by
              refine convexHull_mono ?_
              intro x hx
              rw [mem_zero_one_points_iff (Nat.le_refl n) ((lovasz_schrijver_N^[t]) P) x]
              refine ⟨?_, ?_⟩
              · exact convexHull_zero_one_points_subset_lovasz_schrijver_iterate P
                  hP_polyhedron t (subset_convexHull ℝ S hx)
              · exact (mem_zero_one_points_iff (Nat.le_refl n) P x).1 hx |>.2
        _ ⊆ N₊((lovasz_schrijver_N^[t]) P) :=
          convexHull_zero_one_points_subset_lovasz_schrijver_N_plus ((lovasz_schrijver_N^[t]) P)
        _ ⊆ N((lovasz_schrijver_N^[t]) P) :=
          lovasz_schrijver_N_plus_subset_N ((lovasz_schrijver_N^[t]) P)
        _ = (lovasz_schrijver_N^[t + 1]) P := by
          simp [Function.iterate_succ_apply']

private theorem lovasz_schrijver_iterate_subset_sequential_convexification
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n)) :
    ∀ {t : ℕ}, (ht : t ≤ n) →
      (lovasz_schrijver_N^[t]) P ⊆ sequential_convexification_iter (Nat.le_refl n) P ht
  | 0, ht => by
      simp [sequential_convexification_iter_zero (Nat.le_refl n) P]
  | t + 1, ht => by
      have ht_prev : t ≤ n := Nat.le_of_succ_le ht
      calc
        (lovasz_schrijver_N^[t + 1]) P
            = N((lovasz_schrijver_N^[t]) P) := by
                simp [Function.iterate_succ_apply']
        _ ⊆ coordinate_lift_project_hull ((lovasz_schrijver_N^[t]) P)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) :=
            lovasz_schrijver_N_subset_coordinate_lift_project_hull ((lovasz_schrijver_N^[t]) P)
              (by
                intro x hx
                exact hP_subset <|
                  lovasz_schrijver_iterate_subset_self P
                    hP_polyhedron.convex t hx)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)
        _ ⊆ coordinate_lift_project_hull (sequential_convexification_iter (Nat.le_refl n) P ht_prev)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩) :=
            coordinate_lift_project_hull_mono
              (lovasz_schrijver_iterate_subset_sequential_convexification P hP_polyhedron
                hP_subset ht_prev)
              (Fin.castLE (Nat.le_refl n) ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) ht⟩)
        _ = sequential_convexification_iter (Nat.le_refl n) P ht := by
            rw [sequential_convexification_iter_succ (Nat.le_refl n) P ht]

/-- Let `P ⊆ [0,1]^n` be a polyhedron, let
`S = {x ∈ P : x_j ∈ {0,1} for j = 1, …, n}`, and let `N` denote the Lovász-Schrijver iterate
operator. Then `Nⁿ(P) = conv(S)`. Here `S` is formalized as
`zero_one_points (Nat.le_refl n) P`. -/
theorem nth_iterate_eq_convexHull_zero_one_points
    (P : Set (Fin n → ℝ))
    (hP_polyhedron : is_polyhedron P)
    (hP_subset : P ⊆ prefix_unit_box (Nat.le_refl n)) :
    (lovasz_schrijver_N^[n]) P = convexHull ℝ (zero_one_points (Nat.le_refl n) P) := by
  refine Set.Subset.antisymm ?_ ?_
  · calc
      (lovasz_schrijver_N^[n]) P ⊆
          sequential_convexification_iter (Nat.le_refl n) P (Nat.le_refl n) :=
        lovasz_schrijver_iterate_subset_sequential_convexification P hP_polyhedron hP_subset
          (Nat.le_refl n)
      _ = convexHull ℝ (zero_one_points (Nat.le_refl n) P) :=
        sequential_convexification_iter_eq_convexHull_zero_one_points
          (Nat.le_refl n) P hP_polyhedron hP_subset
  · exact convexHull_zero_one_points_subset_lovasz_schrijver_iterate P hP_polyhedron n

end LovaszSchrijver
