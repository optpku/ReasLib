/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.NNReal.Basic
public import ReasLib.Analysis.Convex.Sublinear
import Mathlib.Tactic.GCongr

/-!
# Sublinear bounds for finitely supported sums

For a real-valued sublinear map on a real module, the value at a finitely
supported linear combination with nonnegative coefficients is bounded above
by the same combination of the individual values. The coefficients need no
normalization.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 6.5.
-/

public section

/-- The value of a sublinear map on a finitely supported nonnegative weighted sum
is at most the corresponding weighted sum of its values. -/
theorem Function.Sublinear.map_finsupp_sum_le
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {ψ : E → ℝ}
    (hψ : ψ.Sublinear) (y : E →₀ NNReal) :
    ψ (y.sum (fun r a ↦ (a : ℝ) • r)) ≤ y.sum (fun r a ↦ ψ r * (a : ℝ)) := by
  classical
  -- Induct on the finite support so the sublinear estimate is used one coefficient at a time.
  induction y using Finsupp.induction with
  | zero =>
      simp [Function.Sublinear.map_zero hψ]
  | @single_add r a y hr ha ih =>
      have hsum_vec :
          (Finsupp.single r a + y).sum (fun s b ↦ (b : ℝ) • s) =
            (a : ℝ) • r + y.sum (fun s b ↦ (b : ℝ) • s) := by
        rw [Finsupp.sum_add_index']
        · simp
        · simp
        · intro s b₁ b₂
          simp [NNReal.coe_add, add_smul]
      have hsum_cut :
          (Finsupp.single r a + y).sum (fun s b ↦ ψ s * (b : ℝ)) =
            ψ r * (a : ℝ) + y.sum (fun s b ↦ ψ s * (b : ℝ)) := by
        rw [Finsupp.sum_add_index']
        · simp
        · simp
        · intro s b₁ b₂
          simp [NNReal.coe_add, left_distrib]
      -- Split off the singleton contribution, then use homogeneity on that one coefficient.
      calc
        ψ ((Finsupp.single r a + y).sum (fun s b ↦ (b : ℝ) • s)) =
            ψ ((a : ℝ) • r + y.sum (fun s b ↦ (b : ℝ) • s)) := by
              rw [hsum_vec]
        _ ≤ ψ ((a : ℝ) • r) + ψ (y.sum (fun s b ↦ (b : ℝ) • s)) :=
          hψ.subadditive _ _
        _ = (a : ℝ) * ψ r + ψ (y.sum (fun s b ↦ (b : ℝ) • s)) := by
              rw [hψ.smul_nonneg r (a : ℝ) (by exact_mod_cast a.2)]
        _ ≤ (a : ℝ) * ψ r + y.sum (fun s b ↦ ψ s * (b : ℝ)) := by
              gcongr
        _ = (Finsupp.single r a + y).sum (fun s b ↦ ψ s * (b : ℝ)) := by
              rw [hsum_cut]
              ring
