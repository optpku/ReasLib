/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Exchangeability
public import ReasLib.Probability.Moments.Variance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Covariance of exchangeable families

In a square-integrable exchangeable family, all distinct pairs have the
same covariance. For a family of size `n` with at least two members, the
variance of the sum is `n` times the common variance plus `n * (n - 1)`
times the common covariance. Nonnegativity of the variance of the sum
therefore bounds the covariance below by the negative common variance
divided by `n - 1`. Applying the bound to arbitrarily long prefixes gives
nonnegative covariance for the first two terms of an infinite sequence.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u

namespace IsExchangeable

variable {Ω : Type u} [MeasurableSpace Ω]

/-- An exchangeable family has the same mixed-product law on any two
distinct coordinates. -/
private theorem product_identDistrib_of_ne
    (μ : Measure Ω) {n : ℕ} (X : Fin n → Ω → ℝ)
    (h_exchangeable : IsExchangeable X μ) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    IdentDistrib (fun ω ↦ X a ω * X b ω) (fun ω ↦ X c ω * X d ω) μ μ := by
  let u : Fin 2 ↪ Fin n := Function.Embedding.embFinTwo hab
  let v : Fin 2 ↪ Fin n := Function.Embedding.embFinTwo hcd
  have htuple :
      IdentDistrib (fun ω i ↦ X (u i) ω) (fun ω i ↦ X (v i) ω) μ μ :=
    (isExchangeable_iff_identDistrib_of_pairwise_distinct X μ).mp h_exchangeable 2 u v
  have hmul : Measurable (fun z : Fin 2 → ℝ ↦ z 0 * z 1) := by
    exact (measurable_pi_apply 0).mul (measurable_pi_apply 1)
  -- Proof comment: project the common two-point tuple law through the multiplication observable.
  simpa only [u, v, Function.comp_def, Function.Embedding.embFinTwo_apply_zero,
    Function.Embedding.embFinTwo_apply_one] using htuple.comp hmul

/-- All off-diagonal covariances of a finite square-integrable exchangeable family under a
probability measure are equal. -/
theorem covariance_eq_of_ne
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    (h_exchangeable : IsExchangeable X μ) (h_memLp : ∀ k, MemLp (X k) 2 μ)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    cov[X a, X b; μ] = cov[X c, X d; μ] := by
  have hprod_int :
      μ[X a * X b] = μ[X c * X d] := by
    -- Proof comment: the mixed moment is the expectation of the two-point product observable, so
    -- the product-law helper rewrites it directly.
    simpa [Pi.mul_apply] using
      (product_identDistrib_of_ne (μ := μ) X h_exchangeable hab hcd).integral_eq
  have ha_int : μ[X a] = μ[X c] := by
    simpa using (h_exchangeable.identDistrib a c).integral_eq
  have hb_int : μ[X b] = μ[X d] := by
    simpa using (h_exchangeable.identDistrib b d).integral_eq
  -- Proof comment: after `covariance_eq_sub`, all three moments match by exchangeability.
  rw [covariance_eq_sub (h_memLp a) (h_memLp b), covariance_eq_sub (h_memLp c) (h_memLp d),
    hprod_int, ha_int, hb_int]

/-- The variance of the sum of a square-integrable exchangeable family under a probability
measure is the sum of `n` marginal variances and `n * (n - 1)` equal off-diagonal covariances. -/
theorem variance_sum_eq
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    {i j : Fin n} (hij : i ≠ j) (h_exchangeable : IsExchangeable X μ)
    (h_memLp : ∀ k, MemLp (X k) 2 μ) :
    Var[∑ k, X k; μ] =
      (n : ℝ) * Var[X i; μ] + ((n * (n - 1) : ℕ) : ℝ) * cov[X i, X j; μ] := by
  rw [variance_sum_eq_sum_variance_add_sum_covariance_off_diagonal h_memLp]
  have hdiag :
      ∑ k, Var[X k; μ] = (n : ℝ) * Var[X i; μ] := by
    -- Proof comment: every marginal has the same variance because every coordinate has the same
    -- one-dimensional law.
    calc
      ∑ k, Var[X k; μ] = ∑ k : Fin n, Var[X i; μ] := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simpa using (h_exchangeable.identDistrib k i).variance_eq
      _ = (n : ℝ) * Var[X i; μ] := by
          simp
  have hoffdiag :
      ∑ k, ∑ l ∈ Finset.univ.erase k, cov[X k, X l; μ] =
        ((n * (n - 1) : ℕ) : ℝ) * cov[X i, X j; μ] := by
    -- Proof comment: each ordered off-diagonal pair contributes the same covariance, and there
    -- are exactly `n * (n - 1)` such pairs.
    calc
      ∑ k, ∑ l ∈ Finset.univ.erase k, cov[X k, X l; μ] =
          ∑ k, ∑ l ∈ Finset.univ.erase k, cov[X i, X j; μ] := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hkl : k ≠ l := by
              exact fun hEq ↦ (Finset.mem_erase.mp hl).1 hEq.symm
            exact covariance_eq_of_ne (μ := μ) (X := X) h_exchangeable h_memLp hkl hij
      _ = ∑ k : Fin n, ((n - 1 : ℕ) : ℝ) * cov[X i, X j; μ] := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * cov[X i, X j; μ] := by
            simp [mul_assoc]
      _ = ((n * (n - 1) : ℕ) : ℝ) * cov[X i, X j; μ] := by
            rw [Nat.cast_mul]
  -- Proof comment: substitute the diagonal and off-diagonal collapses into Bienayme's formula.
  rw [hdiag, hoffdiag]

-- Proof sketch: apply nonnegativity of `Var[∑ i : Fin n, X i; μ]`, expand it by
-- `ProbabilityTheory.variance_sum`, and use exchangeability to identify every diagonal term with
-- `Var[X₁; μ]` and every off-diagonal term with `cov[X₁, X₂; μ]`.
/-- For a square-integrable exchangeable family of size `n` under a probability measure, the
covariance between distinct coordinates is at least `-(n - 1)⁻¹` times the first coordinate’s
variance. -/
theorem covariance_ge_neg_inv_mul_variance
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (X : Fin n → Ω → ℝ)
    {i j : Fin n} (hij : i ≠ j) (h_exchangeable : IsExchangeable X μ)
    (h_memLp : ∀ k, MemLp (X k) 2 μ) :
    cov[X i, X j; μ] ≥ -((1 : ℝ) / (n - 1 : ℝ)) * Var[X i; μ] := by
  have h_two_le : 2 ≤ n := by
    omega
  have hvar_nonneg : 0 ≤ Var[∑ k, X k; μ] := variance_nonneg _ _
  rw [variance_sum_eq (μ := μ) (X := X) hij h_exchangeable h_memLp] at hvar_nonneg
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) h_two_le
  have hn_sub_pos : 0 < (n - 1 : ℝ) := by
    have hn_one_lt : (1 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) h_two_le
    linarith
  have h_one_le : 1 ≤ n := by
    omega
  have hlinear_scaled :
      0 ≤ (n : ℝ) * (Var[X i; μ] + (n - 1 : ℝ) * cov[X i, X j; μ]) := by
    calc
      0 ≤ (n : ℝ) * Var[X i; μ] + (((n * (n - 1) : ℕ) : ℝ)) * cov[X i, X j; μ] := hvar_nonneg
      _ = (n : ℝ) * (Var[X i; μ] + (n - 1 : ℝ) * cov[X i, X j; μ]) := by
            rw [Nat.cast_mul, Nat.cast_sub h_one_le]
            ring
  have hlinear : 0 ≤ Var[X i; μ] + (n - 1 : ℝ) * cov[X i, X j; μ] := by
    -- Proof comment: divide the variance-of-sum inequality by the positive factor `n`.
    exact nonneg_of_mul_nonneg_right hlinear_scaled hn_pos
  have hdiv : -Var[X i; μ] / (n - 1 : ℝ) ≤ cov[X i, X j; μ] := by
    -- Proof comment: rearrange the linear inequality and divide by the positive factor `n - 1`.
    refine (div_le_iff₀ hn_sub_pos).2 ?_
    linarith
  -- Proof comment: rewrite the lower bound into the textbook form.
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

private theorem nonneg_of_lower_bounds_inv_succ_mul (a x : ℝ)
    (hx : ∀ m : ℕ, -((1 : ℝ) / (m + 1 : ℝ)) * a ≤ x) :
    0 ≤ x := by
  have hlim :
      Filter.Tendsto (fun m : ℕ ↦ -((1 : ℝ) / (m + 1 : ℝ)) * a) Filter.atTop (nhds 0) := by
    simpa [one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-a)
  exact le_of_tendsto' hlim hx

/-- Under a probability measure, coordinates `0` and `1` of a square-integrable exchangeable
real sequence have nonnegative covariance. The nonnegative variance of the sum of the first
`m + 2` coordinates yields the covariance lower bound `-(1 / (m + 1)) * Var[X 0; μ]`, which
tends to zero. -/
theorem covariance_zero_one_nonneg {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : IsExchangeable X μ) (hX_sq : ∀ n, MemLp (X n) 2 μ) :
    0 ≤ cov[X 0, X 1; μ] := by
  refine nonneg_of_lower_bounds_inv_succ_mul (Var[X 0; μ]) (cov[X 0, X 1; μ]) ?_
  intro m
  simpa [div_eq_mul_inv, show ((m : ℝ) + 2 - 1) = (m + 1 : ℝ) by ring] using
    IsExchangeable.covariance_ge_neg_inv_mul_variance μ (X ∘ Fin.val)
      (show (0 : Fin (m + 2)) ≠ 1 by simp)
      (hX.comp_embedding Fin.valEmbedding) (fun i ↦ hX_sq i)

end IsExchangeable
