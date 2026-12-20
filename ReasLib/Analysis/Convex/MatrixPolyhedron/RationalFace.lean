/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.Constraints.ExposedFace
import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rationality of nonempty exposed faces

A nonempty face exposed by a valid linear inequality on a rational polyhedron
is rational even when the exposing coefficients and level are real. In a rational
matrix description the face is obtained by making a subset of the original rows
tight. Appending the negatives of those rows enforces the equalities while
retaining rational coefficients.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 5.2.2.
-/

open scoped Matrix

variable {n : ℕ} in
/-- The nonempty equality face of a valid inequality on a rational polyhedron is rational,
even when the exposing row and level are real. -/
public theorem is_rational_polyhedron.face_set_of_nonempty
    (P : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P)
    {c : Fin n → ℝ}
    {δ : ℝ}
    (hvalid : is_valid_inequality P c δ)
    (hFace_nonempty : (face_set P c δ).Nonempty) :
    is_rational_polyhedron (face_set P c δ) := by
  classical
  rcases is_rational_polyhedron_iff.mp hP_rational with ⟨m, A, b, hP_eq⟩
  let AReal : Matrix (Fin m) (Fin n) ℝ := A.map (Rat.castHom ℝ)
  let bReal : Fin m → ℝ := fun i ↦ (b i : ℝ)
  have hFace_exposed :
      IsExposed ℝ (primal_feasible_region AReal bReal) (face_set P c δ) := by
    have hPrimal : P = primal_feasible_region AReal bReal := hP_eq
    rw [← hPrimal]
    exact isExposed_face_set_of_valid_inequality hvalid
  obtain ⟨I, hI⟩ :=
    exists_eq_active_constraint_face_of_isExposed
      AReal bReal (face_set P c δ) hFace_exposed hFace_nonempty
  let AauxQ : Matrix (Fin (m + m)) (Fin n) ℚ :=
    Fin.append A (fun i' j ↦ if i' ∈ I then -A i' j else 0)
  let bauxQ : Fin (m + m) → ℚ :=
    Fin.append b (fun i' ↦ if i' ∈ I then -b i' else 0)
  have hAuxA :
      activeConstraintFaceMatrix AReal I = AauxQ.map (Rat.castHom ℝ) := by
    ext i j
    refine Fin.addCases ?_ ?_ i
    · intro i'
      have hrow : AauxQ (Fin.castAdd m i') = A i' := by
        exact Fin.append_left (fun k j ↦ A k j)
          (fun k j ↦ if k ∈ I then -A k j else 0) i'
      rw [activeConstraintFaceMatrix_castAdd]
      change AReal i' j = ↑(AauxQ (Fin.castAdd m i') j)
      rw [hrow]
      simp [AReal]
    · intro i'
      by_cases hi : i' ∈ I
      · rw [activeConstraintFaceMatrix_natAdd_of_mem AReal I i' hi]
        have hrow : AauxQ (Fin.natAdd m i') = fun j ↦ if i' ∈ I then -A i' j else 0 := by
          simpa [AauxQ] using
            (Fin.append_right A (fun i' j ↦ if i' ∈ I then -A i' j else 0) i')
        change (-AReal i') j = ↑(AauxQ (Fin.natAdd m i') j)
        rw [hrow]
        simp [AReal, hi]
      · rw [activeConstraintFaceMatrix_natAdd_of_not_mem AReal I i' hi]
        have hrow : AauxQ (Fin.natAdd m i') = fun j ↦ if i' ∈ I then -A i' j else 0 := by
          simpa [AauxQ] using
            (Fin.append_right A (fun i' j ↦ if i' ∈ I then -A i' j else 0) i')
        change (0 : ℝ) = ↑(AauxQ (Fin.natAdd m i') j)
        rw [hrow]
        simp [hi]
  have hAuxb :
      activeConstraintFaceRhs bReal I = fun i ↦ (bauxQ i : ℝ) := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro i'
      have hrow : bauxQ (Fin.castAdd m i') = b i' := by
        simp [bauxQ]
      rw [activeConstraintFaceRhs_castAdd]
      change bReal i' = ↑(bauxQ (Fin.castAdd m i'))
      rw [hrow]
    · intro i'
      by_cases hi : i' ∈ I
      · rw [activeConstraintFaceRhs_natAdd_of_mem bReal I i' hi]
        have hrow : bauxQ (Fin.natAdd m i') = if i' ∈ I then -b i' else 0 := by
          simpa [bauxQ] using
            (Fin.append_right b (fun i' ↦ if i' ∈ I then -b i' else 0) i')
        change -bReal i' = ↑(bauxQ (Fin.natAdd m i'))
        rw [hrow]
        simp [bReal, hi]
      · rw [activeConstraintFaceRhs_natAdd_of_not_mem bReal I i' hi]
        have hrow : bauxQ (Fin.natAdd m i') = if i' ∈ I then -b i' else 0 := by
          simpa [bauxQ] using
            (Fin.append_right b (fun i' ↦ if i' ∈ I then -b i' else 0) i')
        change (0 : ℝ) = ↑(bauxQ (Fin.natAdd m i'))
        rw [hrow]
        simp [hi]
  refine is_rational_polyhedron_iff.mpr ⟨m + m, AauxQ, bauxQ, ?_⟩
  change face_set P c δ = primal_feasible_region (AauxQ.map (Rat.castHom ℝ)) _
  rw [hI]
  rw [active_constraint_face_eq_polyhedronAux]
  rw [hAuxA, hAuxb]
