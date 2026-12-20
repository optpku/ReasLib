/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Variance and standard deviation

Standard deviation is the square root of variance. For a square-integrable
real random variable, variance is the minimum expected squared distance to a
constant and is zero exactly when the variable equals its mean almost surely.
A finite bound on extended variance gives square integrability, and together
with a bound on the mean it controls the second moment.

The variance of a finite sum expands into the sum of the individual variances
and the off-diagonal covariances. For pairwise uncorrelated variables, only
the individual variances contribute.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 5–7.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

universe u

namespace ProbabilityTheory

/-- The standard deviation of a real random variable is the square root of its variance. -/
@[expose] noncomputable def standardDeviation {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (Var[X; μ])

variable {Ω : Type u} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- A square-integrable real random variable on a probability space has variance zero
exactly when it equals its expectation almost surely. -/
theorem variance_eq_zero_iff_ae_eq_integral (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ X =ᵐ[μ] fun _ ↦ μ[X] := by
  constructor
  · exact ae_eq_integral_of_variance_eq_zero hX
  · intro hX_const
    rw [variance_congr hX_const, variance_eq_integral measurable_const.aemeasurable]
    simp

/-- For a square-integrable real random variable on a probability space, the expected squared
distance to any constant `x` is at least its variance. The expectation attains this bound. -/
theorem variance_le_integral_sub_sq (hX : MemLp X 2 μ) (x : ℝ) :
    Var[X; μ] ≤ μ[fun ω ↦ (X ω - x) ^ 2] := by
  let Y : Ω → ℝ := fun ω ↦ X ω - x
  have hY : MemLp Y 2 μ := hX.sub (memLp_const x)
  calc
    Var[X; μ] = Var[Y; μ] := (variance_sub_const hX.aestronglyMeasurable x).symm
    _ ≤ μ[fun ω ↦ (X ω - x) ^ 2] := variance_le_expectation_sq hY.aestronglyMeasurable

/-- Under a probability measure, the second moment of a square-integrable real random variable
dominates the square of its expectation. -/
theorem sq_integral_le_integral_sq (hX : MemLp X 2 μ) :
    μ[X] ^ 2 ≤ μ[X ^ 2] := by
  rw [← sub_nonneg, ← variance_eq_sub hX]
  exact variance_nonneg X μ

/-- An almost everywhere strongly measurable real function on a probability space is square
integrable if its extended variance is bounded by a finite nonnegative real. -/
lemma memLp_two_of_evariance_le {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) {C : NNReal}
    (hC : eVar[f; P] ≤ (C : ENNReal)) : MemLp f 2 P := by
  exact (evariance_lt_top_iff_memLp hf_meas).mp (lt_of_le_of_lt hC ENNReal.coe_lt_top)

/-- For an almost everywhere strongly measurable real function on a probability space, bounds
on its absolute expectation and extended variance give an upper bound on its second moment
equal to the square of the expectation bound plus the variance bound. -/
lemma integral_sq_le_sq_mean_bound_add_evariance_bound
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) {Cm Cv : NNReal}
    (hmean : |P[f]| ≤ (Cm : ℝ)) (hvar : eVar[f; P] ≤ (Cv : ENNReal)) :
    ∫ ω, (f ω) ^ 2 ∂P ≤ (Cm : ℝ) ^ 2 + (Cv : ℝ) := by
  have hLp : MemLp f 2 P := memLp_two_of_evariance_le hf_meas hvar
  have hvar_real : Var[f; P] ≤ (Cv : ℝ) := by
    change (eVar[f; P]).toReal ≤ (Cv : ℝ)
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hvar
  have hmean_sq : P[f] ^ 2 ≤ (Cm : ℝ) ^ 2 :=
    sq_le_sq' (abs_le.mp hmean).1 (abs_le.mp hmean).2
  calc
    ∫ ω, (f ω) ^ 2 ∂P = P[f ^ 2] := rfl
    _ = Var[f; P] + P[f] ^ 2 := sub_eq_iff_eq_add.mp (variance_eq_sub hLp).symm
    _ ≤ (Cv : ℝ) + (Cm : ℝ) ^ 2 := add_le_add hvar_real hmean_sq
    _ = (Cm : ℝ) ^ 2 + (Cv : ℝ) := add_comm _ _

open scoped BigOperators in
/-- Under a probability measure, the variance of a finite sum of square-integrable real
random variables is the sum of their variances plus the ordered sum of off-diagonal
covariances (Bienaymé formula). -/
theorem variance_sum_eq_sum_variance_add_sum_covariance_off_diagonal {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) :
    Var[∑ i, X i; μ] =
      (∑ i, Var[X i; μ]) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ] := by
  calc
    Var[∑ i, X i; μ] = ∑ i, ∑ j, cov[X i, X j; μ] := variance_sum hX
    _ = ∑ i, (cov[X i, X i; μ] + ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ]) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsplit :=
            Finset.sum_erase_add Finset.univ
              (fun j ↦ cov[X i, X j; μ]) (Finset.mem_univ i)
          rw [add_comm] at hsplit
          exact hsplit.symm
    _ = ∑ i, (Var[X i; μ] + ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ]) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [covariance_self (hX i).aemeasurable]
    _ = (∑ i, Var[X i; μ]) + ∑ i, ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ] := by
          rw [Finset.sum_add_distrib]

open scoped BigOperators in
/-- Under a probability measure, the variance of a finite sum of pairwise uncorrelated
square-integrable real random variables is the sum of their variances. -/
theorem variance_sum_eq_sum_variance_of_pairwise_uncorrelated {m : ℕ}
    {X : Fin m → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (h_uncorr : Pairwise fun i j ↦ cov[X i, X j; μ] = 0) :
    Var[∑ i, X i; μ] = ∑ i, Var[X i; μ] := by
  rw [variance_sum_eq_sum_variance_add_sum_covariance_off_diagonal hX]
  have hoffdiag : ∑ i, ∑ j ∈ Finset.univ.erase i, cov[X i, X j; μ] = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact h_uncorr (fun hij ↦ hji hij.symm)
  rw [hoffdiag, add_zero]

/-- For square-integrable real random variables on a finite measure space,
`Var(Y) ≥ 2 Cov(Y,T) - Var(T)` follows from the nonnegativity of `Var(Y - T)`. -/
lemma variance_ge_two_cov_sub_variance {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsFiniteMeasure μ] {Y T : Ω' → ℝ} (hY : MemLp Y 2 μ) (hT : MemLp T 2 μ) :
    variance Y μ ≥ 2 * covariance Y T μ - variance T μ := by
  have h := variance_nonneg (Y - T) μ
  rw [variance_sub hY hT] at h
  linarith

end ProbabilityTheory
