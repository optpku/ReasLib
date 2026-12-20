/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The signed area determinant of a planar triangle

`PlanarTriangle.det u v w` is the determinant of the edge vectors `v - u` and
`w - u`, equal to twice the signed area of the triangle. If the determinant
vanishes and the first edge is nonzero, the second edge is a scalar multiple of
the first. This gives the nonvanishing result for noncollinear vertices.
-/

public section

open scoped Pointwise

/-- The determinant giving twice the signed area of the triangle with vertices `u`, `v`, and `w`
in `ℝ²`. -/
@[expose] noncomputable def PlanarTriangle.det
    (u v w : (Fin 2 → ℝ)) : ℝ :=
  (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)

/-- A noncollinear planar triangle has nonzero signed area. -/
lemma PlanarTriangle.det_ne_zero_of_not_collinear
    {u v w : (Fin 2 → ℝ)}
    (hnotcol : ¬ Collinear ℝ ({u, v, w} : Set (Fin 2 → ℝ))) :
    PlanarTriangle.det u v w ≠ 0 := by
  intro hdet
  have hvu : v ≠ u := by
    intro hvu
    apply hnotcol
    subst v
    simpa [Set.pair_comm] using collinear_pair ℝ u w
  apply hnotcol
  rw [collinear_iff_of_mem (show u ∈ ({u, v, w} : Set (Fin 2 → ℝ)) by simp)]
  refine ⟨v - u, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hpu | hpv | hpw
  · -- The base point has scalar coordinate zero on the line through `u` and `v`.
    subst p
    exact ⟨0, by simp⟩
  · -- The second point has scalar coordinate one on the same line.
    subst p
    exact ⟨1, by simp⟩
  · -- Vanishing of the determinant expresses the third point as a scalar multiple of the
    -- direction `v - u`; choose a nonzero coordinate of that direction.
    subst p
    by_cases hzero : v 0 - u 0 = 0
    · have hone : v 1 - u 1 ≠ 0 := by
        intro hone
        apply hvu
        funext k
        fin_cases k
        · exact sub_eq_zero.mp hzero
        · exact sub_eq_zero.mp hone
      refine ⟨(w 1 - u 1) / (v 1 - u 1), ?_⟩
      funext k
      fin_cases k
      · have hwzero : w 0 - u 0 = 0 := by
          unfold PlanarTriangle.det at hdet
          have hprod : (v 1 - u 1) * (w 0 - u 0) = 0 := by
            simpa [hzero] using congrArg Neg.neg hdet
          exact (mul_eq_zero.mp hprod).resolve_left hone
        simp [smul_eq_mul, hzero]
        linarith
      · simp [smul_eq_mul]
        field_simp <;> try ring
    · refine ⟨(w 0 - u 0) / (v 0 - u 0), ?_⟩
      funext k
      fin_cases k
      · simp [smul_eq_mul]
        field_simp <;> try ring
      · simp [smul_eq_mul]
        field_simp <;> try ring
        unfold PlanarTriangle.det at hdet
        nlinarith
