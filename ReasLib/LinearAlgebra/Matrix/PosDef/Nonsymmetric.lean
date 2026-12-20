/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
New material is released under Apache 2.0 license as described in the file LICENSE.

Adapted material is licensed under MIT.
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: ReasLib, Shangtong Zhang
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.SpectrumExtrema

/-!
# Definiteness of real matrix quadratic forms

Strict positive and negative definiteness of a real matrix quadratic form do not require symmetry
of the matrix. The symmetrization gives a positive definiteness criterion and a uniform Euclidean
lower bound. Both signs imply invertibility of the original matrix.
-/

public section

namespace Matrix

variable {α : Type*} [Fintype α] (A : Matrix α α ℝ)

/-- The quadratic form of a real square matrix is strictly positive on every nonzero vector. -/
class PosDefAsymm : Prop where
  /-- The quadratic form evaluated at a nonzero vector is positive. -/
  pd : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

private theorem add_transpose_quadraticForm (x : α → ℝ) :
    x ⬝ᵥ ((A + Aᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  rw [add_mulVec, dotProduct_add, dotProduct_transpose_mulVec, two_mul]

/-- A real matrix has a strictly positive quadratic form exactly when its unnormalized
symmetrization is positive definite. -/
theorem posDefAsymm_iff : PosDefAsymm A ↔ Matrix.PosDef (A + Aᵀ) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_add_transpose_self A
    · intro x hx
      rw [star_trivial, add_transpose_quadraticForm]
      exact mul_pos (by norm_num) (h.pd x hx)
  · intro h
    constructor
    intro x hx
    have hpos := h.2 hx
    rw [star_trivial, add_transpose_quadraticForm] at hpos
    linarith

open scoped RealInnerProductSpace

/-- A real matrix has a strictly positive quadratic form exactly when the form bounds
the squared Euclidean length of every vector by a uniform positive factor. -/
theorem posDefAsymm_iff'
    {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    PosDefAsymm A ↔ ∃ η, 0 < η ∧ ∀ x, η * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  constructor
  · intro h
    by_cases hα : Nonempty α
    · have hsymm := (posDefAsymm_iff A).mp h
      have hη := lambdaMin_pos_of_posDef (A + Aᵀ) hsymm
      refine ⟨lambdaMin (A + Aᵀ) / 2, div_pos hη (by norm_num), ?_⟩
      intro x
      let y : EuclideanSpace ℝ α := WithLp.toLp 2 x
      have hnorm : ‖y‖ ^ 2 = x ⬝ᵥ x := by
        simpa [y, dotProduct, pow_two] using EuclideanSpace.real_norm_sq_eq y
      have hbound := lambdaMin_mul_normSq_le_inner_toEuclideanLin (A + Aᵀ) hsymm y
      rw [hnorm, real_inner_comm y, inner_toEuclideanLin_eq_dotProduct_mulVec] at hbound
      change lambdaMin (A + Aᵀ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A + Aᵀ) *ᵥ x) at hbound
      rw [add_transpose_quadraticForm] at hbound
      linarith only [hbound]
    · simp at hα
      refine ⟨1, zero_lt_one, ?_⟩
      simp [dotProduct]
  · rintro ⟨η, hηpos, hη⟩
    constructor
    intro x hx
    have hxx : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hx
    exact (mul_pos hηpos hxx).trans_le (hη x)

/-- The quadratic form of a real square matrix is strictly negative on every nonzero vector. -/
class NegDefAsymm : Prop where
  /-- The negated matrix has a strictly positive quadratic form. -/
  nd : PosDefAsymm (-A)

/-- A real matrix with a strictly positive quadratic form is a unit. -/
theorem PosDefAsymm.isUnit [DecidableEq α] {A : Matrix α α ℝ}
    (h : PosDefAsymm A) : IsUnit A := by
  apply isUnit_toLin'_iff.mp
  apply A.toLin'.isUnit_iff_ker_eq_bot.mpr
  apply ker_toLin'_eq_bot_iff.mpr
  intro x hx
  by_contra hne
  have hpos := h.pd x hne
  simp [hx] at hpos

/-- A real matrix with a strictly negative quadratic form is a unit. -/
theorem NegDefAsymm.isUnit [DecidableEq α] {A : Matrix α α ℝ}
    (h : NegDefAsymm A) : IsUnit A := by
  simpa only [neg_neg] using h.nd.isUnit.neg

end Matrix
