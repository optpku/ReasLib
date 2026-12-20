/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import ReasLib.Analysis.Convex.MatrixPolyhedron
import Mathlib.Algebra.CharP.Invertible
import ReasLib.Analysis.Convex.MatrixPolyhedron.FaceDimension
import ReasLib.LinearAlgebra.AffineSubspace.Direction

/-!
# Existence of vertices of polyhedra

A nonempty real polyhedron has a vertex, in the sense of an extreme point,
exactly when it is pointed. Equivalently, its lineality space is trivial.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.10.
-/

public section

variable {n : ℕ} {P : Set (Fin n → ℝ)}

/-- A nonempty real polyhedron has a vertex, equivalently an extreme point, exactly when
it is pointed. -/
theorem polyhedron_extremePoints_nonempty_iff_is_pointed
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty ↔ is_pointed ℝ P := by
  rcases is_polyhedron_iff.mp hP_polyhedron with ⟨m, A, b, rfl⟩
  constructor
  · rintro ⟨x, hx_extreme⟩
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
    intro r hr
    rcases mem_extremePoints_iff_left.mp hx_extreme with ⟨hxP, hx_isExtreme⟩
    -- A lineality direction keeps both opposite translates of the extreme point
    -- inside the polyhedron.
    have hx_minus : x - r ∈ primal_feasible_region A b := by
      simpa [sub_eq_add_neg] using (mem_linealitySpace_iff.mp hr) hxP (-1 : ℝ)
    have hx_plus : x + r ∈ primal_feasible_region A b := by
      simpa using (mem_linealitySpace_iff.mp hr) hxP (1 : ℝ)
    have hx_open : x ∈ openSegment ℝ (x - r) (x + r) := by
      simpa using (mem_openSegment_sub_add (𝕜 := ℝ) x r)
    -- Extremality forces the left endpoint of that segment to be the extreme point itself.
    exact sub_eq_self.mp (hx_isExtreme (x - r) hx_minus (x + r) hx_plus hx_open)
  · intro hP_pointed
    have hlineality_eq_bot : linealitySubmodule ℝ (primal_feasible_region A b) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro r hr
      exact
        (is_pointed_iff_eq_zero_of_mem_linealitySpace.mp hP_pointed) r
          (mem_linealitySubmodule_iff.mp hr)
    have hk_lineality :
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) ≤ 0 := by
      rw [hlineality_eq_bot]
      simp
    -- Trivial lineality gives a nonempty exposed face of affine dimension zero.
    obtain ⟨F, hF_nonempty, hF_exposed, hF_dim⟩ :=
      exists_nonempty_face_of_finrank_between_linealitySpace_and_polyhedron
        A b hP_nonempty 0 hk_lineality (Nat.zero_le _)
    obtain ⟨x, hF_eq⟩ :=
      exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
        hF_nonempty hF_dim
    have hsingleton_extreme :
        IsExtreme ℝ (primal_feasible_region A b) ({x} : Set (Fin n → ℝ)) := by
      simpa [hF_eq] using hF_exposed.isExtreme
    -- A singleton exposed face identifies its unique point as an extreme point of the polyhedron.
    exact ⟨x, hsingleton_extreme.mem_extremePoints⟩

/-- For a nonempty polyhedron, having a vertex is equivalent to the nonemptiness of its extreme
points, and this criterion can be written as triviality of the lineality space. -/
theorem polyhedron_extremePoints_nonempty_iff_linealitySpace_eq_zero
    (hP_polyhedron : is_polyhedron P)
    (hP_nonempty : P.Nonempty) :
    (P.extremePoints ℝ).Nonempty ↔ linealitySpace ℝ P = ({0} : Set (Fin n → ℝ)) := by
  rw [← is_pointed_iff]
  exact polyhedron_extremePoints_nonempty_iff_is_pointed hP_polyhedron hP_nonempty
