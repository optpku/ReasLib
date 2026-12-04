/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Log-likelihood from counts of finite observations

For a finite sample of observation labels and a linear prediction `K f`,
the sum of the log predictions over the sample can be grouped by label.
If each label count equals the sample size times a given frequency,
the sum equals the sample size times the frequency-weighted log sum.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

namespace Matrix

open scoped BigOperators

/-- A sum of values of `φ` along a finite observation map `y` can be regrouped as a sum
of each value of `φ` weighted by the corresponding fiber cardinality. -/
private lemma sum_observations_eq_sum_count_mul
    {m r : ℕ} (φ : Fin m → ℝ) (y : Fin r → Fin m) :
    ∑ k, φ (y k) = ∑ i, ((Finset.univ.filter fun k : Fin r ↦ y k = i).card : ℝ) * φ i := by
  -- First rewrite the sum as a sum over observed-value fibers.
  calc
    ∑ k, φ (y k) = ∑ i, ∑ k ∈ Finset.univ with y k = i, φ i := by
      simpa using
        (Finset.sum_fiberwise'
          (s := (Finset.univ : Finset (Fin r)))
          (g := y)
          (f := φ)).symm
    _ = ∑ i, ((Finset.univ.filter fun k : Fin r ↦ y k = i).card : ℝ) * φ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_const, nsmul_eq_mul]

/-- For a finite realization `y` whose counts are `N i = r * g i`, the observed-data
log-likelihood for the linear model `Matrix.mulVec K f` is the sum of model logarithms
weighted by `g` and scaled by the sample size `r`. -/
theorem sum_log_mulVec_eq_weighted_sum
    {m n r : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (y : Fin r → Fin m) (N : Fin m → ℕ) (hN : ∀ i, (N i : ℝ) = (r : ℝ) * g i)
    (hy : ∀ i, (Finset.univ.filter fun k : Fin r ↦ y k = i).card = N i) :
    ∑ k, Real.log (Matrix.mulVec K f (y k)) =
      (r : ℝ) * ∑ i, g i * Real.log (Matrix.mulVec K f i) := by
  let φ : Fin m → ℝ := fun i ↦ Real.log (Matrix.mulVec K f i)
  -- Regroup the repeated log terms by observed value and then substitute the count formulas.
  calc
    ∑ k, Real.log (Matrix.mulVec K f (y k)) =
        ∑ i, ((Finset.univ.filter fun k : Fin r ↦ y k = i).card : ℝ) * φ i := by
      simpa [φ] using sum_observations_eq_sum_count_mul φ y
    _ = ∑ i, (N i : ℝ) * φ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hy i]
    _ = ∑ i, ((r : ℝ) * g i) * φ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hN i]
    _ = ∑ i, (r : ℝ) * (g i * φ i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    _ = (r : ℝ) * ∑ i, g i * φ i := by
      rw [Finset.mul_sum]
    _ = (r : ℝ) * ∑ i, g i * Real.log (Matrix.mulVec K f i) := by
      simp [φ]

end Matrix
