/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
public import ReasLib.Optimization.LineSearch.Profile
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line search for affine quadratic objectives

The profile along the negative gradient is a scalar quadratic polynomial.
For a positive-definite matrix, its exact step on the nonnegative ray is
the squared gradient norm divided by the quadratic form at the gradient.
-/

public section

namespace LineSearch

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a symmetric matrix `A`, the profile of an affine quadratic objective along
its negative gradient `-g` is the scalar quadratic with linear coefficient
`-‖g‖ ^ 2` and quadratic coefficient `(1 / 2) * inner ℝ (A.toEuclideanLin g) g`. -/
theorem profile_quadraticObjective_negGradient
    (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ)
    (hA : A.IsSymm) (f : EuclideanSpace ℝ n) :
    let g := b + A.toEuclideanLin f
    profile (quadraticObjective A b c) f (-g) =
      fun τ : ℝ ↦
        quadraticObjective A b c f - τ * ‖g‖ ^ 2 +
          (1 / 2 : ℝ) * τ ^ 2 * inner ℝ (A.toEuclideanLin g) g := by
  dsimp only
  funext τ
  let g := b + A.toEuclideanLin f
  let s := τ • (-g)
  rw [profile_apply, quadraticObjective_eq_at_reference_add_gradient_displacement A b c hA f s,
    gradient_quadraticObjective A b c hA, add_comm (A.toEuclideanLin f) b]
  have hlinear : dotProduct g.ofLp s.ofLp = inner ℝ g s := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hlinear, ← Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec,
    real_inner_comm (A.toEuclideanLin s) s]
  have h1 : inner ℝ g s = -(τ * ‖g‖ ^ 2) := by
    rw [show s = τ • (-g) from rfl, inner_smul_right, inner_neg_right,
      real_inner_self_eq_norm_sq]
    ring
  have h2 : inner ℝ (A.toEuclideanLin s) s = τ ^ 2 * inner ℝ (A.toEuclideanLin g) g := by
    rw [show s = τ • (-g) from rfl, map_smul, map_neg, inner_smul_left, inner_smul_right,
      inner_neg_left, inner_neg_right]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [h1, h2]
  change quadraticObjective A b c f + -(τ * ‖g‖ ^ 2) +
      (1 / 2 : ℝ) * (τ ^ 2 * inner ℝ (A.toEuclideanLin g) g) =
    quadraticObjective A b c f - τ * ‖g‖ ^ 2 +
      (1 / 2 : ℝ) * τ ^ 2 * inner ℝ (A.toEuclideanLin g) g
  ring

/-- For a positive-definite matrix, the squared gradient norm divided by the
quadratic form at the gradient minimizes the negative-gradient profile on the
nonnegative ray. At a stationary point the profile is constant and the step is zero. -/
theorem isMinOn_profile_quadraticObjective_negGradient
    (A : Matrix n n ℝ) (b : EuclideanSpace ℝ n) (c : ℝ) (hA : A.PosDef)
    (f : EuclideanSpace ℝ n) :
    IsMinOn
      (profile (quadraticObjective A b c) f (-(b + A.toEuclideanLin f)))
      (Set.Ici (0 : ℝ))
      (‖b + A.toEuclideanLin f‖ ^ 2 /
        inner ℝ (A.toEuclideanLin (b + A.toEuclideanLin f)) (b + A.toEuclideanLin f)) := by
  have hsymm : A.IsSymm := by simpa only [Matrix.isHermitian_iff_isSymm] using hA.isHermitian
  rw [profile_quadraticObjective_negGradient A b c hsymm f]
  set g : EuclideanSpace ℝ n := b + A.toEuclideanLin f
  intro τ _
  by_cases hg : g = 0
  · simp [hg]
  · set q : ℝ := inner ℝ (A.toEuclideanLin g) g
    have hqpos : 0 < q := hA.inner_toEuclideanLin_self_pos hg
    have hkey : quadraticObjective A b c f - (‖g‖ ^ 2 / q) * ‖g‖ ^ 2 +
          (1 / 2 : ℝ) * (‖g‖ ^ 2 / q) ^ 2 * q =
        quadraticObjective A b c f - τ * ‖g‖ ^ 2 + (1 / 2 : ℝ) * τ ^ 2 * q -
          (1 / 2 : ℝ) * q * (τ - ‖g‖ ^ 2 / q) ^ 2 := by
      field_simp [hqpos.ne']
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * q * (τ - ‖g‖ ^ 2 / q) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hqpos.le) (sq_nonneg _)
    change quadraticObjective A b c f - (‖g‖ ^ 2 / q) * ‖g‖ ^ 2 +
        (1 / 2 : ℝ) * (‖g‖ ^ 2 / q) ^ 2 * q ≤
      quadraticObjective A b c f - τ * ‖g‖ ^ 2 + (1 / 2 : ℝ) * τ ^ 2 * q
    linarith

end LineSearch
