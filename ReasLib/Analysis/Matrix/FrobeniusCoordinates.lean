/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.NormNum

/-!
# Euclidean coordinates for the Frobenius norm

Flattening a finite real matrix into its row-column coordinates gives a real
linear isometric equivalence with Euclidean space. The coordinate inner
product with itself computes the squared Frobenius norm. If two distinct
matrices have the same Frobenius distance from a third matrix, their midpoint
is strictly closer to it.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 5 (least-change midpoint argument).
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix

universe u v

variable {m : Type u} {n : Type v}

/-- Read matrix entries as Euclidean coordinates indexed by row-column pairs. -/
private def frobeniusEntries (A : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) :=
  WithLp.toLp 2 (fun ij ↦ A ij.1 ij.2)

/-- Reassemble a matrix from its Euclidean entry coordinates. -/
private def fromFrobeniusEntries (entries : EuclideanSpace ℝ (m × n)) :
    Matrix m n ℝ :=
  Matrix.of (fun row col ↦ entries (row, col))

/-- Reassembling the entry vector recovers the matrix. -/
private theorem fromFrobeniusEntries_leftInverse :
    Function.LeftInverse fromFrobeniusEntries (frobeniusEntries : Matrix m n ℝ → _) := by
  -- The reassembled entry reads the original matrix at the same row and column.
  intro A
  exact Matrix.ext fun row col ↦ rfl

/-- Flattening the reassembled matrix recovers the entry vector. -/
private theorem fromFrobeniusEntries_rightInverse :
    Function.RightInverse fromFrobeniusEntries (frobeniusEntries : Matrix m n ℝ → _) := by
  -- At a coordinate pair, flattening reads exactly the entry placed there by reassembly.
  intro entries
  refine PiLp.ext fun ⟨row, col⟩ ↦ ?_
  rfl

/-- Flattening preserves matrix addition. -/
private theorem frobeniusEntries_add (A B : Matrix m n ℝ) :
    frobeniusEntries (A + B) = frobeniusEntries A + frobeniusEntries B := by
  -- Both additions take place entry by entry.
  refine PiLp.ext fun index ↦ ?_
  simp only [PiLp.add_apply, frobeniusEntries, PiLp.toLp_apply, Matrix.add_apply]

/-- Flattening preserves real scalar multiplication. -/
private theorem frobeniusEntries_smul (scalar : ℝ) (A : Matrix m n ℝ) :
    frobeniusEntries (scalar • A) = scalar • frobeniusEntries A := by
  -- Both scalar actions multiply each entry by the same real number.
  refine PiLp.ext fun index ↦ ?_
  simp only [PiLp.smul_apply, frobeniusEntries, PiLp.toLp_apply, Matrix.smul_apply]

variable [Fintype m] [Fintype n]

/-- The Euclidean norm of the entry vector is the Frobenius norm of the matrix. -/
private theorem frobeniusEntries_norm (A : Matrix m n ℝ) :
    ‖frobeniusEntries A‖ = ‖A‖ := by
  -- The sum over coordinate pairs is the nested Frobenius sum of squared entry norms.
  simp only [EuclideanSpace.norm_eq, frobeniusEntries,
    Fintype.sum_prod_type, frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]

/-- The real-linear isometry from Frobenius matrices to the Euclidean space of their entries. -/
@[expose] noncomputable def frobeniusEuclidean : Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) where
  toFun A := WithLp.toLp 2 (fun ij ↦ A ij.1 ij.2)
  invFun entries := Matrix.of (fun row col ↦ entries (row, col))
  left_inv := by exact fromFrobeniusEntries_leftInverse
  right_inv := by exact fromFrobeniusEntries_rightInverse
  map_add' := by exact frobeniusEntries_add
  map_smul' := by exact frobeniusEntries_smul
  norm_map' := by exact frobeniusEntries_norm

/-- The forward isometry reads the entry at a row-column pair. -/
theorem frobeniusEuclidean_apply (A : Matrix m n ℝ) (ij : m × n) :
    (frobeniusEuclidean A) ij = A ij.1 ij.2 := by
  -- The forward map uses the coordinate reading function.
  rfl

/-- The inverse isometry puts each coordinate in the corresponding matrix entry. -/
theorem frobeniusEuclidean_symm_apply (entries : EuclideanSpace ℝ (m × n)) (row : m) (col : n) :
    (frobeniusEuclidean.symm entries) row col = entries (row, col) := by
  -- The inverse map uses the coordinate reassembly function.
  rfl

/-- The squared Frobenius norm of a finite real matrix is the self-inner-product of its
entry vector in Euclidean space. -/
theorem frobenius_norm_sq_eq_entries_inner (M : Matrix m n ℝ) :
    let entries : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 (fun ij ↦ M ij.1 ij.2)
    ‖M‖ ^ 2 = inner ℝ entries entries := by
  change ‖M‖ ^ 2 = inner ℝ (frobeniusEuclidean M) (frobeniusEuclidean M)
  rw [real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-- The midpoint of two distinct real matrices at equal Frobenius distances from `B`
is strictly closer to `B` in the Frobenius norm. -/
theorem frobenius_norm_midpoint_sub_lt
    {A₁ A₂ B : Matrix m n ℝ}
    (hNorm : ‖A₁ - B‖ = ‖A₂ - B‖) (hne : A₁ ≠ A₂) :
    ‖((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) - B‖ < ‖A₁ - B‖ := by
  let e : Matrix m n ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m × n) := frobeniusEuclidean
  have hNormVec : ‖e (A₁ - B)‖ = ‖e (A₂ - B)‖ := by
    simpa only [e.norm_map] using hNorm
  have hNeVec : e (A₁ - B) ≠ e (A₂ - B) := by
    intro h
    exact hne (sub_left_inj.mp (e.injective h))
  have hMid :
      ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂) - B =
        (1 / 2 : ℝ) • ((A₁ - B) + (A₂ - B)) := by
    rw [smul_add, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  rw [hMid, ← e.norm_map ((1 / 2 : ℝ) • ((A₁ - B) + (A₂ - B))),
    ← e.norm_map (A₁ - B), e.map_smul, e.map_add]
  exact (norm_midpoint_lt_iff hNormVec).2 hNeVec

end Matrix
