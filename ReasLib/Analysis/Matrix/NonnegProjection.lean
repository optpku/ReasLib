/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.Filter.Extr
public import ReasLib.LinearAlgebra.Matrix.NonnegProjection
import ReasLib.Analysis.Matrix.Frobenius

/-! # Frobenius projection onto entrywise nonnegative matrices -/

open scoped BigOperators Matrix.Norms.Frobenius

universe u v

/-- For a nonnegative scalar `y`, its squared distance to `x` is at least the squared
distance from `x` to `max 0 x` plus the squared distance from `y` to `max 0 x`. -/
private lemma sqResidualMaxZeroAddSqLe {x y : ℝ} (hy : 0 ≤ y) :
    (x - max 0 x) ^ 2 + (y - max 0 x) ^ 2 ≤ (x - y) ^ 2 := by
  rcases le_total x 0 with hx | hx
  · -- Clamping to zero leaves a nonnegative cross term in the competitor's residual.
    have hcross := mul_nonneg (neg_nonneg.mpr hx) hy
    simp only [max_eq_left hx, sub_zero]
    nlinarith only [hcross]
  · -- When no clamping is needed, the two sides are equal.
    simp only [max_eq_right hx, sub_self, zero_pow two_ne_zero, zero_add]
    rw [← neg_sub, neg_sq]

/-- For an entrywise nonnegative matrix `W`, the squared Frobenius residual from `U` to `W`
is at least the squared residual from `U` to `U.projNonneg` plus the squared Frobenius distance
from `W` to `U.projNonneg`. -/
private lemma Matrix.projNonnegResidualBound {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] (U W : Matrix row col ℝ)
    (hW : W ∈ (Set.Ici (0 : ℝ)).matrix) :
    ‖U - U.projNonneg‖ ^ (2 : ℕ) + ‖W - U.projNonneg‖ ^ (2 : ℕ) ≤ ‖U - W‖ ^ (2 : ℕ) := by
  -- Separate the residual into entries and sum the scalar comparison over both indices.
  simp only [frobenius_norm_sq_eq_sum_sq, Matrix.sub_apply, Matrix.projNonneg_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ sqResidualMaxZeroAddSqLe (Set.mem_matrix.mp hW i j)

/-- The entrywise projection `U.projNonneg` is the unique
entrywise nonnegative minimizer of the squared Frobenius residual from `U`. -/
public theorem Matrix.projNonneg_spec {row : Type u} {col : Type v} [Fintype row] [Fintype col]
    (U V : Matrix row col ℝ) :
    let cone : Set (Matrix row col ℝ) := (Set.Ici (0 : ℝ)).matrix
    (V ∈ cone ∧ IsMinOn (fun W ↦ ‖U - W‖ ^ (2 : ℕ)) cone V) ↔ V = U.projNonneg := by
  -- The clamped matrix is itself a feasible competitor.
  have hproj := Matrix.projNonneg_mem U
  simp only [isMinOn_iff]
  constructor
  · -- A minimizer cannot have positive squared distance to the projection.
    rintro ⟨hV, hmin⟩
    have hcompare : ‖U - V‖ ^ (2 : ℕ) ≤ ‖U - U.projNonneg‖ ^ (2 : ℕ) :=
      hmin U.projNonneg hproj
    have hadd : ‖U - U.projNonneg‖ ^ (2 : ℕ) + ‖V - U.projNonneg‖ ^ (2 : ℕ) ≤
        ‖U - U.projNonneg‖ ^ (2 : ℕ) + 0 := by
      simpa only [add_zero] using (projNonnegResidualBound U V hV).trans hcompare
    have hzero : ‖V - U.projNonneg‖ ^ (2 : ℕ) = 0 :=
      le_antisymm (le_of_add_le_add_left hadd) (sq_nonneg _)
    have hnorm : ‖V - U.projNonneg‖ = 0 := sq_eq_zero_iff.mp hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  · -- The residual bound implies optimality after dropping its nonnegative distance term.
    rintro rfl
    refine ⟨hproj, ?_⟩
    intro W hW
    calc
      ‖U - U.projNonneg‖ ^ (2 : ℕ) ≤
          ‖U - U.projNonneg‖ ^ (2 : ℕ) + ‖W - U.projNonneg‖ ^ (2 : ℕ) :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ ‖U - W‖ ^ (2 : ℕ) := projNonnegResidualBound U W hW
