/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Homogenization
public import ReasLib.Optimization.LinearProgramming
import Mathlib.Tactic.FieldSimp

/-!
# Homogenization of linear inequalities

A point in the homogenized cone of `A x ≤ b) has nonnegative height `t`
and a tail `y` satisfying `A y ≤ t b`. At positive height the scaled
inequalities also imply cone membership, since dividing the tail by `t`
recovers a point in the original feasible region.
-/

open scoped Matrix

public section

namespace primal_feasible_region

variable {m n : ℕ}

/-- A vector in the homogenized cone of a feasible region has nonnegative height, and its
tail satisfies the matrix inequalities with the right-hand side scaled by that height. -/
lemma scaled_inequalities_of_mem_homogenizedCone
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {y : Fin (n + 1) → ℝ}
    (hy : y ∈ homogenized_cone (primal_feasible_region A b)) :
    0 ≤ y 0 ∧
      A *ᵥ (fun j : Fin n ↦ y j.succ) ≤ (y 0) • b := by
  rw [mem_homogenized_cone_iff] at hy
  rcases hy with ⟨t, ht, x, hxHull, rfl⟩
  have hx : x ∈ primal_feasible_region A b := by
    -- The convex hull step collapses because matrix polyhedra are convex.
    rwa [convexHull_eq_self.2 (convex_primal_feasible_region A b)] at hxHull
  rw [mem_primal_feasible_region_iff] at hx
  refine ⟨by simpa [homogenized_point] using ht, ?_⟩
  -- Scale the defining inequalities by the nonnegative homogenizing coordinate.
  have htail :
      (fun j : Fin n ↦ (t • homogenized_point x) j.succ) = t • x := by
    funext j
    simp [homogenized_point]
  intro i
  calc
    (A *ᵥ fun j : Fin n ↦ (t • homogenized_point x) j.succ) i = (A *ᵥ (t • x)) i := by
      rw [htail]
    _ = t * (A *ᵥ x) i := by
      simp [Matrix.mulVec_smul]
    _ ≤ t * b i := mul_le_mul_of_nonneg_left (hx i) ht
    _ = (((t • homogenized_point x) 0) • b) i := by
      simp [homogenized_point]

/-- At strictly positive height, a tail satisfying the scaled matrix inequalities gives a point
of the homogenized cone of the feasible region. -/
lemma cons_mem_homogenizedCone_of_pos
    {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ}
    {t : ℝ}
    {z : Fin n → ℝ}
    (ht : 0 < t)
    (hz : A *ᵥ z ≤ t • b) :
    Fin.cons t z ∈ homogenized_cone (primal_feasible_region A b) := by
  rw [mem_homogenized_cone_iff]
  refine ⟨t, ht.le, (1 / t) • z, ?_, ?_⟩
  · -- Divide the scaled inequalities by the positive height.
    rw [convexHull_eq_self.2 (convex_primal_feasible_region A b), mem_primal_feasible_region_iff]
    intro i
    have hzi : (A *ᵥ z) i ≤ t * b i := by
      simpa using hz i
    have hdiv :
        (1 / t) * (A *ᵥ z) i ≤ (1 / t) * (t * b i) := by
      exact mul_le_mul_of_nonneg_left hzi (div_nonneg zero_le_one ht.le)
    calc
      (A *ᵥ ((1 / t) • z)) i = (1 / t) * (A *ᵥ z) i := by
        simp [Matrix.mulVec_smul, div_eq_mul_inv, mul_comm]
      _ ≤ (1 / t) * (t * b i) := hdiv
      _ = b i := by
        field_simp [ht.ne']
  · -- Reassemble the lifted vector from the normalized point.
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [homogenized_point]
    · intro j
      simp [homogenized_point, div_eq_mul_inv, ht.ne']

end primal_feasible_region
