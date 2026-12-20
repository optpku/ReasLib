/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
public import ReasLib.Optimization.IntegerProgramming.IntegerHull

/-!
# The integer hull under Chvátal closure

The convex hull of a set's integer points is a fixed point of the pure-integer
Chvátal closure. An integer-coefficient linear form takes integer values on
those points, so rounding a valid upper bound down preserves validity there
and hence on their convex hull. Every closure iterate of a rational polyhedron
therefore contains its integer hull.
-/

open scoped Matrix

public section

namespace ChvatalClosure

variable {n : ℕ}

/-- The integer hull of a rational polyhedron lies in the polyhedron. -/
private theorem hull_subset_of_rational_polyhedron
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    IntegerHull.hull P ⊆ P := by
  obtain ⟨m, A, b, rfl⟩ := is_rational_polyhedron_iff.mp hP
  rw [IntegerHull.hull_eq_convexHull]
  exact convexHull_min Set.inter_subset_left
    (convex_primal_feasible_region (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)))

/-- The integer hull of any set `P` is a fixed point of the pure-integer Chvátal closure. -/
theorem pureInteger_integerHull_eq (P : Set (Fin n → ℝ)) :
    pureInteger (IntegerHull.hull P) = IntegerHull.hull P := by
  refine Set.Subset.antisymm (pureInteger_subset _) ?_
  intro x hx
  refine mem_pureInteger_iff.mpr ⟨hx, ?_⟩
  intro c d hvalid
  have hvalid_points :
      is_valid_inequality (IntegerHull.points P) (fun i ↦ (c i : ℝ)) d :=
    is_valid_inequality_convexHull_iff.mp hvalid
  have hrounded_points :
      is_valid_inequality (IntegerHull.points P) (fun i ↦ (c i : ℝ)) (Int.floor d : ℝ) := by
    apply is_valid_inequality_iff.mpr
    intro y hy
    obtain ⟨z, hz⟩ :=
      exists_int_dotProduct_of_mem_integerVectors (c := c) (IntegerHull.mem_points_iff.mp hy).2
    have hy_le := is_valid_inequality_iff.mp hvalid_points hy
    rw [hz] at hy_le ⊢
    have hz_le : z ≤ Int.floor d := Int.le_floor.mpr hy_le
    exact_mod_cast hz_le
  have hrounded_hull :
      is_valid_inequality (IntegerHull.hull P) (fun i ↦ (c i : ℝ)) (Int.floor d : ℝ) :=
    is_valid_inequality_convexHull_iff.mpr hrounded_points
  exact is_valid_inequality_iff.mp hrounded_hull hx

/-- Every pure-integer Chvátal iterate of a rational polyhedron `P` contains its integer hull. -/
theorem integerHull_subset_iterate_pureInteger
    (P : Set (Fin n → ℝ)) (hP : is_rational_polyhedron P) :
    ∀ s : ℕ, IntegerHull.hull P ⊆ (pureInteger^[s]) P
  | 0 => hull_subset_of_rational_polyhedron P hP
  | s + 1 => by
      rw [Function.iterate_succ_apply', ← pureInteger_integerHull_eq P]
      exact pureInteger_mono (integerHull_subset_iterate_pureInteger P hP s)

end ChvatalClosure
