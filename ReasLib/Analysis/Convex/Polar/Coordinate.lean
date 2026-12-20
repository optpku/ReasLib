/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Scaling of coordinate polars

The coordinate unit polar consists of vectors whose dot product with
every point of the given set is at most one. Scaling the set by a
positive scalar scales its unit polar by the reciprocal scalar. The
identity follows by moving the scalar across the dot product.
-/

public section

open scoped Matrix Pointwise

/-- Dilation of the primal set is equivalent to dilation of the dual direction in the unit polar bound. -/
private lemma coordinate_polar_smul_iff {n : ℕ} (C : Set (Fin n → ℝ)) {lam : ℝ} (xStar : Fin n → ℝ) :
    (∀ x ∈ (lam • C), (dotProduct x xStar : ℝ) ≤ 1) ↔
      (∀ x ∈ C, (dotProduct x (lam • xStar) : ℝ) ≤ 1) := by
  constructor
  · intro h x hx
    have hx' : lam • x ∈ lam • C := (Set.mem_smul_set).2 ⟨x, hx, rfl⟩
    have h' : (dotProduct (lam • x) xStar : ℝ) ≤ 1 := h (lam • x) hx'
    simpa [smul_dotProduct, dotProduct_smul] using h'
  · intro h x hx
    rcases (Set.mem_smul_set).1 hx with ⟨y, hyC, rfl⟩
    have h' : (dotProduct y (lam • xStar) : ℝ) ≤ 1 := h y hyC
    simpa [smul_dotProduct, dotProduct_smul] using h'

/-- For a positive scalar, the coordinate unit polar of the dilated set is the inverse dilation
of the original unit polar. -/
theorem coordinate_polar_smul_eq_inv_smul {n : ℕ} (C : Set (Fin n → ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    {xStar | ∀ x ∈ (lam • C), (dotProduct x xStar : ℝ) ≤ 1} =
      lam⁻¹ • {xStar | ∀ x ∈ C, (dotProduct x xStar : ℝ) ≤ 1} := by
  classical
  have hne : lam ≠ 0 := ne_of_gt hlam
  ext xStar
  constructor
  · intro hx
    have hx' : ∀ x ∈ C, (dotProduct x (lam • xStar) : ℝ) ≤ 1 :=
      (coordinate_polar_smul_iff (C := C) (lam := lam) (xStar := xStar)).1 hx
    exact (Set.mem_inv_smul_set_iff₀ hne _ _).2 hx'
  · intro hx
    have hx' : ∀ x ∈ C, (dotProduct x (lam • xStar) : ℝ) ≤ 1 :=
      (Set.mem_inv_smul_set_iff₀ hne _ _).1 hx
    exact (coordinate_polar_smul_iff (C := C) (lam := lam) (xStar := xStar)).2 hx'
