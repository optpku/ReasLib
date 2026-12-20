/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The normalized branching martingale

If an integrable generation-size process has conditional mean `m * Z n`
for the next generation given its history, with `m > 0`, then
`Z n / m^n` is a martingale for the natural filtration. Starting with
one ancestor, the martingale identity gives expected population `m^n`
at generation `n`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 11.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u}

/-- The normalized branching-process sequence `W_n = Z_n / m^n` attached to a real-valued
generation-size process `Z`. -/
public abbrev branchingNormalizedProcess (Z : ℕ → Ω → ℝ) (m : ℝ) : ℕ → Ω → ℝ :=
  fun n ↦ (m ^ n)⁻¹ • Z n

variable [MeasurableSpace Ω]

section Martingale

variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {Z : ℕ → Ω → ℝ} {m : ℝ}

/-- For a positive factor `m`, multiplying by `m` cancels one inverse power of `m`. -/
private theorem branchingNormalizationScalar_cancel (hm : 0 < m) (n : ℕ) (x : ℝ) :
    (m ^ (n + 1))⁻¹ * (m * x) = (m ^ n)⁻¹ * x := by
  have hm0 : m ≠ 0 := hm.ne'
  -- Proof comment: expand `m^(n+1)` and clear the nonzero denominator once.
  field_simp [pow_succ, hm0, mul_assoc]
  ring

-- Proof sketch: show that the normalized process is strongly adapted to the natural filtration of
-- `Z`, use integrability of `Z_n / m^n`, and rewrite the assumed one-step conditional expectation
-- `E[Z_{n+1} | 𝓕_n] = m Z_n` into the normalized identity
-- `E[W_{n+1} | 𝓕_n] = W_n`; then apply `MeasureTheory.martingale_nat`.
/-- On a finite measure space, let `Z` be a strongly measurable and integrable generation-size
process and let `m > 0`. If `E[Z_{n+1} | 𝓕_n] = m Z_n` almost surely for the natural filtration
`𝓕` of `Z`, then the normalized process `W_n = Z_n / m^n` is a martingale for `𝓕`. -/
public theorem branchingNormalizedProcess_martingale (hm : 0 < m)
    (hZ_sm : ∀ n, StronglyMeasurable (Z n)) (hZ_int : ∀ n, Integrable (Z n) μ)
    (h_step : ∀ n,
      μ[Z (n + 1) | (Filtration.natural Z hZ_sm) n] =ᵐ[μ] fun ω ↦ m * Z n ω) :
    Martingale (branchingNormalizedProcess Z m) (Filtration.natural Z hZ_sm) μ := by
  let ℱ : Filtration ℕ ‹MeasurableSpace Ω› := Filtration.natural Z hZ_sm
  let W : ℕ → Ω → ℝ := branchingNormalizedProcess Z m
  have hW_adapted : StronglyAdapted ℱ W := by
    intro n
    -- Proof comment: `W n` is just a deterministic scalar multiple of `Z n`.
    simpa [ℱ, W, branchingNormalizedProcess] using
      (Filtration.stronglyAdapted_natural hZ_sm n).const_smul ((m ^ n)⁻¹)
  have hW_int : ∀ n, Integrable (W n) μ := by
    intro n
    -- Proof comment: integrability is preserved under multiplication by the deterministic factor
    -- `(m^n)⁻¹`.
    simpa [W, branchingNormalizedProcess] using (hZ_int n).smul ((m ^ n)⁻¹)
  have hW_step : ∀ n, μ[W (n + 1) | ℱ n] =ᵐ[μ] W n := by
    intro n
    calc
      μ[W (n + 1) | ℱ n] =ᵐ[μ] (m ^ (n + 1))⁻¹ • μ[Z (n + 1) | ℱ n] := by
        -- Proof comment: pull the deterministic normalization factor through conditional
        -- expectation.
        simpa [ℱ, W, branchingNormalizedProcess] using
          (condExp_smul (μ := μ) ((m ^ (n + 1))⁻¹) (Z (n + 1)) (ℱ n))
      _ =ᵐ[μ] fun ω ↦ (m ^ (n + 1))⁻¹ * (m * Z n ω) := by
        -- Proof comment: replace the successor conditional expectation with the branching-step
        -- formula supplied in the hypotheses.
        exact (h_step n).mono fun ω hω ↦ by
          change (m ^ (n + 1))⁻¹ * μ[Z (n + 1) | ℱ n] ω =
            (m ^ (n + 1))⁻¹ * (m * Z n ω)
          exact congrArg ((m ^ (n + 1))⁻¹ * ·) hω
      _ =ᵐ[μ] W n := by
        -- Proof comment: the normalization cancels one power of `m`, leaving `W n`.
        filter_upwards with ω
        simpa [W, branchingNormalizedProcess, Pi.smul_apply, smul_eq_mul] using
          branchingNormalizationScalar_cancel hm n (Z n ω)
  -- Proof comment: the one-step conditional expectation criterion is exactly `martingale_nat`.
  refine MeasureTheory.martingale_nat hW_adapted hW_int ?_
  intro n
  simpa [ℱ, W] using (hW_step n).symm

end Martingale

section Expectation

variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {Z : ℕ → Ω → ℝ} {m : ℝ}

variable {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} [SigmaFiniteFiltration μ ℱ]

-- Proof sketch: the martingale property makes the expectations of `W_n` constant in `n`. Since
-- `W_0 = Z_0 = 1` almost surely, `E[W_n] = 1`; multiplying by `m^n` gives `E[Z_n] = m^n`.
/-- On a probability space with a sigma-finite filtration and `m > 0`, suppose the normalized
branching process `Z_n / m^n` is a martingale and the population starts from one ancestor almost
surely. Then the population expectations satisfy `E[Z_n] = m^n`. -/
public theorem branchingProcess_expectation_eq_pow_mean (hm : 0 < m)
    (hW : Martingale (branchingNormalizedProcess Z m) ℱ μ) (hZ0 : ∀ᵐ ω ∂μ, Z 0 ω = 1)
    (n : ℕ) :
    μ[fun ω ↦ Z n ω] = m ^ n := by
  let W : ℕ → Ω → ℝ := branchingNormalizedProcess Z m
  have hW_mart : Martingale W ℱ μ := by
    simpa [W] using hW
  have hW_mean_eq : μ[W n] = μ[W 0] := by
    -- Proof comment: a martingale has the same expectation at every deterministic time.
    simpa [setIntegral_univ] using (hW_mart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
  have hW0_ae : W 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    -- Proof comment: the normalization at time `0` is trivial, so `W₀ = Z₀ = 1` almost surely.
    have hZ0_eq : Z 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) := hZ0
    simpa [W, branchingNormalizedProcess] using hZ0_eq
  have hW0_mean : μ[W 0] = (1 : ℝ) := by
    rw [integral_congr_ae hW0_ae]
    simp
  have hZ_recover : Z n = (m ^ n) • W n := by
    -- Proof comment: multiplying the normalized population by `m^n` recovers `Z_n`.
    funext ω
    simp [W, branchingNormalizedProcess, pow_ne_zero _ hm.ne']
  calc
    μ[fun ω ↦ Z n ω] = μ[(m ^ n) • W n] := by rw [hZ_recover]
    _ = (m ^ n) * μ[W n] := by
      simpa [smul_eq_mul] using MeasureTheory.integral_smul (m ^ n) (W n)
    _ = (m ^ n) * 1 := by rw [hW_mean_eq, hW0_mean]
    _ = m ^ n := by ring

end Expectation
