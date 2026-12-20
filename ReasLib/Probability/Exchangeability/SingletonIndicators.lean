/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Exchangeability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.HasLaw
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Exchangeable singleton indicators

The indicators of individual points of `Fin n` form an exchangeable,
square-integrable family under the uniform probability measure. When
`n ≥ 2`, each indicator has positive variance, and any two distinct
indicators attain the covariance lower bound for a finite exchangeable
family.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

/-- In the real singleton-indicator family on `Fin n`, the `i`-th coordinate is the indicator of
the event that the sampled state equals `i`. -/
@[expose]
def finSingletonIndicator (n : ℕ) : Fin n → Fin n → ℝ :=
  fun i ω ↦ if ω = i then 1 else 0

private theorem two_le_ne_zero {n : ℕ} (h_n : 2 ≤ n) : n ≠ 0 := by
  omega

/-- The uniform probability law on `Fin n` for `n ≠ 0`, induced by the uniform probability mass
function. -/
@[expose]
def uniformFinProbability (n : ℕ) (h_nz : n ≠ 0) :
    ProbabilityMeasure (Fin n) :=
  let p := @PMF.uniformOnFintype (Fin n) inferInstance
    (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h_nz))
  ⟨p.toMeasure, inferInstance⟩

/-- The uniform law on `Fin n` is invariant under permutations of the
sample space. -/
private theorem map_uniformFinProbability_perm
    (n : ℕ) (h_nz : n ≠ 0) (ρ : Equiv.Perm (Fin n)) :
    Measure.map ρ (uniformFinProbability n h_nz : Measure (Fin n)) =
      uniformFinProbability n h_nz := by
  let p := @PMF.uniformOnFintype (Fin n) inferInstance
    (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h_nz))
  change Measure.map ρ p.toMeasure = p.toMeasure
  have hρ_pmf : p.map ρ = p := by
    ext a
    rw [PMF.map_apply]
    refine (tsum_eq_single (ρ.symm a) ?_).trans ?_
    · intro b hb
      have hab : a ≠ ρ b := by
        intro h
        apply hb
        simpa using (congrArg ρ.symm h).symm
      simp [hab]
    · simp [p, PMF.uniformOnFintype_apply]
  -- Proof comment: convert the permutation invariance of the uniform PMF into the corresponding
  -- statement for the induced measure.
  calc
    Measure.map ρ p.toMeasure = (p.map ρ).toMeasure :=
      PMF.toMeasure_map (p := p) (hf := (Measurable.of_discrete : Measurable ρ))
    _ = p.toMeasure := congrArg PMF.toMeasure hρ_pmf

/-- Reindexing the one-hot family by a coordinate permutation agrees
with precomposing the sample point by the ambient permutation matching the tuple. -/
private theorem finSingletonIndicator_tuple_perm {m n : ℕ}
    (u : Fin m ↪ Fin n) (σ : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin n))
    (hρ : ∀ i, ρ (u (σ i)) = u i) :
    (fun ω i ↦ finSingletonIndicator n (u i) (ρ ω)) =
      fun ω i ↦ finSingletonIndicator n (u (σ i)) ω := by
  -- Proof comment: both tuples are indicators of the same singleton after transporting the sample
  -- point by `ρ`.
  funext ω i
  by_cases hω : ω = u (σ i)
  · simp [finSingletonIndicator, hω, hρ i]
  · have hρω : ρ ω ≠ u i := by
      intro hEq
      apply hω
      apply ρ.injective
      rw [hEq, hρ i]
    simp [finSingletonIndicator, hω, hρω]

-- Proof sketch: under the uniform law on `Fin n`, permuting the coordinate labels simply permutes
-- the atoms of the sample space, so the finite-dimensional laws of the indicator family are
-- unchanged.
/-- The singleton-indicator family is exchangeable under the uniform law on nonempty `Fin n`. -/
theorem isExchangeable_finSingletonIndicator (n : ℕ) (h_nz : n ≠ 0) :
    IsExchangeable (finSingletonIndicator n)
      (uniformFinProbability n h_nz) := by
  intro m u σ
  let v := σ.toEmbedding.trans u
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair v u v.injective u.injective
  let μ : Measure (Fin n) := uniformFinProbability n h_nz
  have hρ_law : HasLaw ρ μ μ := by
    refine ⟨(Measurable.of_discrete : Measurable ρ).aemeasurable, ?_⟩
    simpa [μ] using map_uniformFinProbability_perm n h_nz ρ
  have hid_law : HasLaw (fun ω : Fin n ↦ ω) μ μ := by
    refine ⟨measurable_id.aemeasurable, ?_⟩
    simp
  have htuple_meas :
      Measurable
        (fun z : Fin n ↦ fun i : Fin m ↦ finSingletonIndicator n (u i) z) := by
    refine Measurable.of_eval fun i ↦ ?_
    exact Measurable.of_discrete
  have htuple :
      IdentDistrib
        (fun ω i ↦ finSingletonIndicator n (u i) (ρ ω))
        (fun ω i ↦ finSingletonIndicator n (u i) ω)
        μ μ := by
    -- Proof comment: first identify `ρ` with the identity in law under the uniform measure, then
    -- observe the tuple as a measurable function of the sample point.
    simpa only [Function.comp_def] using (hρ_law.identDistrib hid_law).comp htuple_meas
  simpa [μ, finSingletonIndicator_tuple_perm u σ ρ hρ] using htuple

-- Proof sketch: the sample space `Fin n` is finite and the indicator variables take only the
-- values `0` and `1`, hence every coordinate belongs to `L²`.
/-- Every singleton indicator is square integrable under the uniform law on nonempty `Fin n`. -/
theorem memLp_finSingletonIndicator (n : ℕ) (h_nz : n ≠ 0) :
    ∀ i, MemLp (finSingletonIndicator n i) 2
      (uniformFinProbability n h_nz) := by
  intro i
  have hbound :
      ∀ᵐ ω ∂(uniformFinProbability n h_nz : Measure (Fin n)),
        finSingletonIndicator n i ω ∈ Set.Icc (0 : ℝ) 1 := by
    -- Proof comment: each indicator coordinate is pointwise either `0` or `1`.
    filter_upwards with ω
    by_cases hω : ω = i
    · simp [finSingletonIndicator, hω]
    · simp [finSingletonIndicator, hω]
  exact memLp_of_bounded hbound
    ((Measurable.of_discrete :
      Measurable (finSingletonIndicator n i)).aestronglyMeasurable)
    2

/-- Every indicator coordinate has expectation `1 / n` under the
uniform law on `Fin n`. -/
private theorem integral_finSingletonIndicator (n : ℕ) (h_nz : n ≠ 0) (i : Fin n) :
    (uniformFinProbability n h_nz :
      Measure (Fin n))[finSingletonIndicator n i] = (n : ℝ)⁻¹ := by
  let p := @PMF.uniformOnFintype (Fin n) inferInstance
    (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h_nz))
  -- Proof comment: on the finite space `Fin n`, the integral is a finite weighted sum and only
  -- the atom `ω = i` contributes.
  change ∫ ω, finSingletonIndicator n i ω
      ∂p.toMeasure = (n : ℝ)⁻¹
  rw [PMF.integral_eq_sum]
  simp [p, finSingletonIndicator, PMF.uniformOnFintype_apply, ENNReal.toReal_inv]

/-- Two distinct coordinates of the finite indicator family have
covariance `-1 / n^2`. -/
private theorem covariance_finSingletonIndicator
    (n : ℕ) (h_nz : n ≠ 0) {i j : Fin n} (hij : i ≠ j) :
    cov[finSingletonIndicator n i, finSingletonIndicator n j;
      uniformFinProbability n h_nz] =
      -((1 : ℝ) / n ^ 2) := by
  have hMemI := memLp_finSingletonIndicator n h_nz i
  have hMemJ := memLp_finSingletonIndicator n h_nz j
  have hIntI := integral_finSingletonIndicator n h_nz i
  have hIntJ := integral_finSingletonIndicator n h_nz j
  have hMulZero :
      finSingletonIndicator n i *
          finSingletonIndicator n j = 0 := by
    -- Proof comment: distinct one-hot coordinates can never be simultaneously equal to `1`.
    funext ω
    by_cases hωi : ω = i
    · have hij' : ¬ i = j := hij
      simp [finSingletonIndicator, hωi, hij']
    · simp [finSingletonIndicator, hωi]
  have hnReal : (n : ℝ) ≠ 0 := by
    exact_mod_cast h_nz
  rw [covariance_eq_sub hMemI hMemJ, hMulZero, hIntI, hIntJ]
  simp
  field_simp [hnReal]

/-- Each indicator coordinate has variance `(n - 1) / n^2`. -/
private theorem variance_finSingletonIndicator
    (n : ℕ) (h_n : 2 ≤ n) (i : Fin n) :
    Var[finSingletonIndicator n i;
      uniformFinProbability n (two_le_ne_zero h_n)] =
      (n - 1 : ℝ) / n ^ 2 := by
  have h_memLp := memLp_finSingletonIndicator n (two_le_ne_zero h_n) i
  have h_integral :=
    integral_finSingletonIndicator n (two_le_ne_zero h_n) i
  have hsq :
      finSingletonIndicator n i ^ 2 =
        finSingletonIndicator n i := by
    -- Proof comment: indicators are idempotent because they only take the values `0` and `1`.
    funext ω
    by_cases hω : ω = i
    · simp [finSingletonIndicator, hω]
    · simp [finSingletonIndicator, hω]
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast two_le_ne_zero h_n
  -- Proof comment: rewrite the variance as `E[X^2] - E[X]^2` and substitute the indicator
  -- moments.
  rw [variance_eq_sub h_memLp, hsq, h_integral]
  field_simp [hn_real]

-- Proof sketch: under the uniform law each indicator has success probability `1 / n`, so its
-- variance is `((n - 1) / n^2)`, which is positive for `n ≥ 2`.
/-- For `n ≥ 2`, every singleton indicator on uniform `Fin n` has nonzero variance. -/
theorem variance_finSingletonIndicator_ne_zero (n : ℕ) (h_n : 2 ≤ n) :
    ∀ i, Var[finSingletonIndicator n i;
      uniformFinProbability n (by omega)] ≠ 0 := by
  intro i
  rw [variance_finSingletonIndicator n h_n i]
  have hn_pos : 0 < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) h_n
  have hn_sub_pos : 0 < (n - 1 : ℝ) := by
    have hn_one_lt : (1 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) h_n
    linarith
  -- Proof comment: the closed-form variance is strictly positive once `n ≥ 2`.
  have hvar_pos : 0 < (n - 1 : ℝ) / n ^ 2 := by
    refine div_pos hn_sub_pos ?_
    positivity
  linarith

-- Proof sketch: for the explicit indicator family on the uniform finite space, one has
-- `E[X₁ X₂] = 0`, `E[X₁] = 1 / n`, and `Var[X₁] = (n - 1) / n^2`, so the covariance equals
-- `-1 / n^2 = -(n - 1)⁻¹ Var[X₁]`.
/-- For `n ≥ 2`, distinct singleton indicators on uniform `Fin n` have covariance equal to
`-(n - 1)⁻¹` times the variance of the first indicator. -/
theorem covariance_finSingletonIndicator_eq_neg_inv_mul_variance (n : ℕ) (h_n : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) :
    cov[finSingletonIndicator n i,
        finSingletonIndicator n j;
        uniformFinProbability n (by omega)] =
      -((1 : ℝ) / (n - 1 : ℝ)) * Var[finSingletonIndicator n i;
        uniformFinProbability n (by omega)] := by
  rw [covariance_finSingletonIndicator n (two_le_ne_zero h_n) hij,
    variance_finSingletonIndicator n h_n i]
  have hn_sub_ne : (n - 1 : ℝ) ≠ 0 := by
    have hn_one_lt : (1 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) h_n
    linarith
  have hn_real : (n : ℝ) ≠ 0 := by
    exact_mod_cast two_le_ne_zero h_n
  -- Proof comment: substitute the closed-form covariance and variance and simplify.
  field_simp [hn_real, hn_sub_ne]

end ProbabilityTheory

end
