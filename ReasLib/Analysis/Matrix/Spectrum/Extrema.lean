/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib

/-!
# Extremal values of the real matrix spectrum

The least and greatest spectral values of a square real matrix are defined
as the infimum and supremum of its real spectrum. For a real Hermitian matrix
of positive dimension, the greatest spectral value is the first entry in
the decreasing eigenvalue list.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 4 and 6.
-/

@[expose] public section

noncomputable section

namespace Matrix

/-- The infimum of the real spectrum of a square matrix. For a symmetric real matrix of
positive dimension, this is its smallest eigenvalue. -/
abbrev leastEigenvalue {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) : ℝ :=
  sInf (spectrum ℝ H)

/-- The supremum of the real spectrum of a square matrix. For a symmetric real matrix of
positive dimension, this is its largest eigenvalue. -/
abbrev greatestEigenvalue {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ H)


namespace IsHermitian

/-- For a finite real Hermitian matrix with positive index cardinality, the supremum of the
real spectrum is the first entry of its decreasingly ordered eigenvalue list. -/
theorem greatestEigenvalue_eq_eigenvalues₀
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℝ}
    (hX : X.IsHermitian) (hι : 0 < Fintype.card ι) :
    X.greatestEigenvalue = hX.eigenvalues₀ ⟨0, hι⟩ := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i₀ : Fin (Fintype.card ι) := ⟨0, hι⟩
  -- The spectral range uses the reindexed eigenvalues, while the finite list is ordered.
  have hgreatest : IsGreatest (Set.range hX.eigenvalues) (hX.eigenvalues₀ i₀) := by
    refine ⟨⟨e i₀, ?_⟩, ?_⟩
    · change hX.eigenvalues₀ (e.symm (e i₀)) = hX.eigenvalues₀ i₀
      rw [Equiv.symm_apply_apply]
    rintro _ ⟨i, rfl⟩
    change hX.eigenvalues₀ (e.symm i) ≤ hX.eigenvalues₀ i₀
    exact hX.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
  simpa only [Matrix.greatestEigenvalue, hX.spectrum_real_eq_range_eigenvalues] using hgreatest.csSup_eq

end IsHermitian

end Matrix
