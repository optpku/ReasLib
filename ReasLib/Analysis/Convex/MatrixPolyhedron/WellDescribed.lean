/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Geometry.Convex.Conic
public import ReasLib.InformationTheory.EncodingSize
import ReasLib.Analysis.Convex.MatrixPolyhedron.EncodingBounds

/-!
# Well-described rational polyhedra

`WellDescribedPolyhedron` records a rational inequality presentation with
ambient dimension bounded by the input length and a polynomial bound on the
encoding size of each coefficient. Existence of such a certificate is
equivalent to the same dimension bound together with a rational vertex and
ray presentation whose vectors have polynomially bounded encoding size.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.5.
-/

public section

open scoped Matrix Pointwise

variable {n L : ℕ} {P : Set (Fin n → ℝ)}

/-- A well-described polyhedron at input length `L` has ambient dimension `n ≤ L`
and a rational inequality presentation `P = {x | A x ≤ b}` with a specified polynomial
whose value at `L` bounds the encoding size of each entry of `A` and `b`. -/
structure WellDescribedPolyhedron
    (P : Set (Fin n → ℝ))
    (L : ℕ) where
  /-- The ambient dimension is bounded by the input length. -/
  dimension_le_input_length : n ≤ L
  /-- The number of inequalities in the chosen rational presentation of `P`. -/
  rows : ℕ
  /-- The rational matrix in the inequality presentation of `P`. -/
  matrix : Matrix (Fin rows) (Fin n) ℚ
  /-- The rational right-hand side in the inequality presentation of `P`. -/
  rhs : Fin rows → ℚ
  /-- The chosen presentation defines `P`. -/
  eq_polyhedron : P = rational_matrix_polyhedron matrix rhs
  /-- The polynomial controlling the entrywise encoding size bound. -/
  encoding_bound_polynomial : Polynomial ℕ
  /-- Every coefficient of the defining matrix has encoding size polynomially bounded by `L`. -/
  matrix_entry_encoding_bound :
    ∀ i : Fin rows, ∀ j : Fin n,
      EncodingSize.rational (matrix i j) ≤ encoding_bound_polynomial.eval L
  /-- Every entry of the right-hand side vector has encoding size polynomially bounded by `L`. -/
  rhs_entry_encoding_bound :
    ∀ i : Fin rows, EncodingSize.rational (rhs i) ≤ encoding_bound_polynomial.eval L

namespace WellDescribedPolyhedron

/-- A rational inequality system yields a certificate for its solution set when the
ambient dimension is at most `L` and the encoding size of each matrix and right-hand
side entry is at most `p.eval L`. -/
@[expose] def ofRationalSystem
    {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (p : Polynomial ℕ)
    (hn : n ≤ L)
    (hA : ∀ i : Fin m, ∀ j : Fin n, EncodingSize.rational (A i j) ≤ p.eval L)
    (hb : ∀ i : Fin m, EncodingSize.rational (b i) ≤ p.eval L) :
    WellDescribedPolyhedron (rational_matrix_polyhedron A b) L where
  dimension_le_input_length := hn
  rows := m
  matrix := A
  rhs := b
  eq_polyhedron := rfl
  encoding_bound_polynomial := p
  matrix_entry_encoding_bound := hA
  rhs_entry_encoding_bound := hb

/-- A well-described polyhedron is rational because it admits a rational matrix presentation. -/
theorem is_rational_polyhedron
    (hP : WellDescribedPolyhedron P L) :
    _root_.is_rational_polyhedron P :=
  is_rational_polyhedron_iff.mpr ⟨hP.rows, hP.matrix, hP.rhs, hP.eq_polyhedron⟩

/-- Membership in a well-described polyhedron is membership in its chosen rational inequality
presentation. -/
theorem mem_iff
    (hP : WellDescribedPolyhedron P L)
    (x : Fin n → ℝ) :
    x ∈ P ↔
      (hP.matrix.map (Rat.castHom ℝ)) *ᵥ x ≤ fun i ↦ (hP.rhs i : ℝ) := by
  simpa [hP.eq_polyhedron] using mem_rational_matrix_polyhedron hP.matrix hP.rhs x

/-- A well-described polyhedron at input length `L` has dimension at most `L` and a rational
vertex-ray presentation with both families bounded in encoding size by one polynomial at `L`. -/
theorem exists_bounded_rational_vrepresentation
    {P : Set (Fin n → ℝ)}
    {L : ℕ}
    (hP : WellDescribedPolyhedron P L) :
    n ≤ L ∧
      ∃ π : Polynomial ℕ, ∃ k t : ℕ,
        ∃ vertices : Fin k → Fin n → ℚ, ∃ rays : Fin t → Fin n → ℚ,
          P =
              convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
                Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)) ∧
            (∀ i : Fin k, EncodingSize.rationalVector (vertices i) ≤ π.eval L) ∧
            ∀ i : Fin t, EncodingSize.rationalVector (rays i) ≤ π.eval L := by
  refine ⟨hP.dimension_le_input_length, ?_⟩
  simpa only [hP.eq_polyhedron] using
    EncodingSize.exists_bounded_vrep (L := L) hP.matrix hP.rhs

/-- If the dimension is at most `L` and a rational vertex-ray presentation has vector
encoding sizes bounded by `π.eval L`, it yields a well-described inequality certificate at `L`.
An inequality bound at `n + π.eval L` becomes a bound at `L` by polynomial composition. -/
theorem nonempty_of_bounded_vertices_rays
    {P : Set (Fin n → ℝ)}
    {L : ℕ}
    (hnL : n ≤ L)
    {π : Polynomial ℕ}
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (hvertices : ∀ i : Fin k, EncodingSize.rationalVector (vertices i) ≤ π.eval L)
    (hrays : ∀ i : Fin t, EncodingSize.rationalVector (rays i) ≤ π.eval L) :
    Nonempty (WellDescribedPolyhedron P L) := by
  obtain ⟨σ, m, A, b, hmatrix, hA, hb⟩ :=
    EncodingSize.exists_bounded_hrep vertices rays (π.eval L) hvertices hrays
  have hP : P = rational_matrix_polyhedron A b := hrepr.trans hmatrix
  have hcertificate : WellDescribedPolyhedron (rational_matrix_polyhedron A b) L :=
    ofRationalSystem A b (σ.comp (Polynomial.C n + π)) hnL
      (by intro i j; simpa using hA i j)
      (by intro i; simpa using hb i)
  exact ⟨hP.symm ▸ hcertificate⟩

/-- A set has a well-described inequality certificate at input length `L` exactly when its
dimension is at most `L` and it has a finite rational vertex-ray presentation with both
families bounded in encoding size by one polynomial evaluated at `L`. -/
theorem nonempty_iff_bounded_vertices_rays
    (P : Set (Fin n → ℝ))
    (L : ℕ) :
    Nonempty (WellDescribedPolyhedron P L) ↔
      n ≤ L ∧
        ∃ π : Polynomial ℕ, ∃ k t : ℕ,
          ∃ vertices : Fin k → Fin n → ℚ, ∃ rays : Fin t → Fin n → ℚ,
            P =
                convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
                  Conic.finitelyGeneratedCone (R := ℝ) (fun i ↦ fun j ↦ (rays i j : ℝ)) ∧
              (∀ i : Fin k, EncodingSize.rationalVector (vertices i) ≤ π.eval L) ∧
              ∀ i : Fin t, EncodingSize.rationalVector (rays i) ≤ π.eval L := by
  constructor
  · rintro ⟨hP⟩
    exact hP.exists_bounded_rational_vrepresentation
  · rintro ⟨hnL, π, k, t, vertices, rays, hrepr, hvertices, hrays⟩
    exact nonempty_of_bounded_vertices_rays hnL vertices rays hrepr hvertices hrays

end WellDescribedPolyhedron
