/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import ReasLib.LinearAlgebra.Matrix.PosDef.BilinearForm

/-!
# Conjugate families of vectors

A family is conjugate with respect to a real matrix `G` when its vectors are
nonzero and the pairing `d iᵀ G d j` vanishes for distinct indices. Positive
definiteness of `G` makes such a family linearly independent. For the identity
matrix, the pairing is the ordinary dot product.
-/

public section

open scoped Matrix

namespace Matrix

variable {m n : ℕ}

/-- A family is conjugate with respect to a real matrix `G` if every vector is nonzero and
vectors at distinct indices are orthogonal under the bilinear form `G.toBilin'`. -/
@[expose] def IsConjugateFamily (G : Matrix (Fin n) (Fin n) ℝ) (d : Fin m → Fin n → ℝ) : Prop :=
  (∀ i, d i ≠ 0) ∧ G.toBilin'.iIsOrtho d

/-- Each vector in a conjugate family is nonzero. -/
theorem IsConjugateFamily.nonzero {G : Matrix (Fin n) (Fin n) ℝ} {d : Fin m → Fin n → ℝ}
    (hd : G.IsConjugateFamily d) : ∀ i, d i ≠ 0 :=
  hd.1

/-- Vectors at distinct indices in a conjugate family are orthogonal under `G.toBilin'`. -/
theorem IsConjugateFamily.iIsOrtho {G : Matrix (Fin n) (Fin n) ℝ} {d : Fin m → Fin n → ℝ}
    (hd : G.IsConjugateFamily d) : G.toBilin'.iIsOrtho d :=
  hd.2

/-- A family is conjugate with respect to `G` exactly when all its vectors are nonzero and
the matrix pairing `d iᵀ G d j` vanishes for distinct indices `i` and `j`. -/
theorem isConjugateFamily_iff {G : Matrix (Fin n) (Fin n) ℝ} {d : Fin m → Fin n → ℝ} :
    G.IsConjugateFamily d ↔
      (∀ i, d i ≠ 0) ∧ ∀ i j, i ≠ j → dotProduct (d i) (G *ᵥ d j) = 0 := by
  simp only [IsConjugateFamily, LinearMap.BilinForm.iIsOrtho_def, Matrix.toBilin'_apply']

/-- A conjugate family for a real positive definite matrix is linearly independent over `ℝ`. -/
theorem linearIndependent_of_isConjugateFamily {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {d : Fin m → Fin n → ℝ} (hd : G.IsConjugateFamily d) :
    LinearIndependent ℝ d := by
  refine LinearMap.BilinForm.linearIndependent_of_iIsOrtho hd.iIsOrtho ?_
  intro i
  exact ne_of_gt (hG.toBilin'_apply_self_pos (hd.nonzero i))

/-- Conjugacy for the identity matrix is equivalent to pairwise dot-product orthogonality
together with nonzeroness of every vector. -/
theorem isConjugateFamily_one_iff {d : Fin m → Fin n → ℝ} :
    (1 : Matrix (Fin n) (Fin n) ℝ).IsConjugateFamily d ↔
      (∀ i, d i ≠ 0) ∧ ∀ i j, i ≠ j → dotProduct (d i) (d j) = 0 := by
  simpa only [Matrix.one_mulVec] using
    (isConjugateFamily_iff (G := (1 : Matrix (Fin n) (Fin n) ℝ)) (d := d))

end Matrix
