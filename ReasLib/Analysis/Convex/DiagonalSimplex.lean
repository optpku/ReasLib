/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import ReasLib.Analysis.Matrix.EuclideanSeminorm
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Diagonal metrics on the standard simplex

A positive-definite diagonal matrix defines a norm bound cutting out a
localization set in the standard simplex. The module also constructs
the simplex point whose coordinates are proportional to the reciprocals
of the diagonal entries. It proves that the normalization constant
is positive and that the normalized coordinates sum to one.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

public section

noncomputable section

open scoped BigOperators

namespace ReasLib.DiagonalSimplex

/-- A point of the real standard simplex on coordinates indexed by `Fin n`. -/
abbrev Point (n : ℕ+) := ↥(standardSimplex ℝ (Fin (n : ℕ)))

/-- A real diagonal positive-definite matrix indexed by `Fin n`. -/
abbrev Metric (n : ℕ+) :=
  {D : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) ℝ // D.IsDiag ∧ D.PosDef}

variable {n : ℕ+}

/-- The localization set `Q(r) = {x ∈ Δ_n : ‖x‖_D ≤ r}`. -/
@[expose] def localizationSet
    (D : Metric n) (r : ℝ) : Set (Point n) :=
  {x | positiveDefMatrixNorm D.1 D.2.2 ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm x) ≤ r}

-- Proof sketch: unfold `localizationSet`.
/-- Membership in `localizationSet D r` is exactly the bound `‖x‖_D ≤ r`
inside the simplex. -/
theorem mem_localizationSet_iff
    (D : Metric n) (r : ℝ) (x : Point n) :
    x ∈ localizationSet D r ↔
      positiveDefMatrixNorm D.1 D.2.2 ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ).symm x) ≤ r :=
  Iff.rfl

/-- The ambient-vector formula
`x₀ = D⁻¹ \bar ε_n / (\bar ε_n, D⁻¹ \bar ε_n)`,
written in diagonal coordinates as normalized reciprocals of the positive diagonal entries. -/
@[expose] def reciprocalDiagonalVector
    (D : Metric n) : Fin (n : ℕ) → ℝ :=
  fun i ↦ (D.1 i i)⁻¹ / ∑ j : Fin (n : ℕ), (D.1 j j)⁻¹

-- Proof sketch: unfold `reciprocalDiagonalVector`.
/-- The `i`-th coordinate of `reciprocalDiagonalVector D` is
`D_{ii}^{-1} / ∑ⱼ D_{jj}^{-1}`. -/
theorem reciprocalDiagonalVector_apply
    (D : Metric n) (i : Fin (n : ℕ)) :
    reciprocalDiagonalVector D i =
      (D.1 i i)⁻¹ / ∑ j : Fin (n : ℕ), (D.1 j j)⁻¹ :=
  rfl

/-- The sum of reciprocal diagonal entries of a positive-definite matrix of positive
size is strictly positive. -/
theorem reciprocalDiagonalSum_pos
    (D : Metric n) :
    0 < ∑ j : Fin (n : ℕ), (D.1 j j)⁻¹ := by
  let i0 : Fin (n : ℕ) := ⟨0, n.2⟩
  -- Each reciprocal diagonal entry is nonnegative because the diagonal is positive.
  refine Finset.sum_pos' ?_ ?_
  · intro i _
    exact inv_nonneg.mpr (le_of_lt (D.2.2.diag_pos (i := i)))
  -- The explicit index `0` contributes a strictly positive reciprocal.
  refine ⟨i0, by simp, inv_pos.mpr (D.2.2.diag_pos (i := i0))⟩

-- Proof sketch: use positivity of the diagonal entries to show all reciprocal coordinates are
-- nonnegative, and compute the sum of the normalized reciprocals to be `1`.
/-- The normalized reciprocal-diagonal vector belongs to the standard simplex. -/
theorem reciprocalDiagonalVector_mem_stdSimplex
    (D : Metric n) :
    reciprocalDiagonalVector D ∈ standardSimplex ℝ (Fin (n : ℕ)) :=
  by
    let s : ℝ := ∑ j : Fin (n : ℕ), (D.1 j j)⁻¹
    have hsum_pos : 0 < s := by
      -- The simplex normalization denominator is positive by the reciprocal-diagonal helper.
      simpa [s] using reciprocalDiagonalSum_pos D
    refine ⟨?_, ?_⟩
    · intro i
      -- Each coordinate is a quotient of nonnegative quantities.
      rw [reciprocalDiagonalVector_apply]
      rw [show (∑ j : Fin (n : ℕ), (D.1 j j)⁻¹) = s by rfl]
      exact div_nonneg
        (inv_nonneg.mpr (le_of_lt (D.2.2.diag_pos (i := i))))
        hsum_pos.le
    · -- Summing the normalized coordinates collapses to `s / s = 1`.
      calc
        ∑ i : Fin (n : ℕ), reciprocalDiagonalVector D i
            = (∑ i : Fin (n : ℕ), (D.1 i i)⁻¹) / s := by
                simp [reciprocalDiagonalVector, s, Finset.sum_div]
        _ = 1 := by
          simpa [s] using div_self hsum_pos.ne'

/-- The initial simplex point
`x₀ = D⁻¹ \bar ε_n / (\bar ε_n, D⁻¹ \bar ε_n)`. -/
@[expose] def reciprocalDiagonalPoint
    (D : Metric n) : Point n :=
  ⟨reciprocalDiagonalVector D,
    reciprocalDiagonalVector_mem_stdSimplex D⟩

-- Proof sketch: unfold `reciprocalDiagonalPoint`.
/-- Coercing `reciprocalDiagonalPoint D` to the ambient space recovers the normalized
reciprocal vector. -/
theorem reciprocalDiagonalPoint_val
    (D : Metric n) :
    ↑(reciprocalDiagonalPoint D) =
      reciprocalDiagonalVector D :=
  rfl

end ReasLib.DiagonalSimplex
