/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ReasLib.MeasureTheory.MeasurableSpace.Exchangeable
public import ReasLib.Probability.Exchangeability.Reindexing

/-!
# Conditional expectation for exchangeable sequences

For an exchangeable sequence under a finite measure, conditioning an
integrable measurable functional on the σ-algebra invariant under
permutations of the first `n` coordinates gives the average over those
permutations, almost surely. In particular, for an exchangeable real
sequence on a probability space, the conditional expectation of the first
coordinate is the empirical mean of the first `n` coordinates for positive
`n`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]
variable {μ : Measure Ω}
variable {X : ℕ → Ω → E}
variable {φ : (ℕ → E) → ℝ}

/-- Under a finite measure, a measurable real functional of a measurable exchangeable sequence
and its prefix permutation have the same integral on every event in the `n`-exchangeable
sigma-algebra. -/
private theorem setIntegral_eq_on_nExchangeable_event_of_isExchangeable [IsFiniteMeasure μ]
    (hX : IsExchangeable X μ) (hswap_meas : Measurable (Function.swap X)) (hφ_meas : Measurable φ)
    (n : ℕ) (ρ : Equiv.Perm (Fin n)) {A : Set Ω} (hA : MeasurableSet[nExchangeableSigmaAlgebra (Function.swap X) n] A) :
    ∫ ω in A, φ (Function.swap X ω) ∂μ =
      ∫ ω in A, φ (permutePrefix n ρ (Function.swap X ω)) ∂μ := by
  rcases (measurableSet_nExchangeableSigmaAlgebra_iff n (Function.swap X) A).1 hA with
    ⟨B, hB_meas, hB_symm, hA_eq⟩
  have hA_meas : MeasurableSet A := (nExchangeableSigmaAlgebra_le hswap_meas n) _ hA
  let ψ : (ℕ → E) → ℝ := B.indicator φ
  have hψ_meas : Measurable ψ := hφ_meas.indicator hB_meas
  have hψ_int :
      ∫ ω, ψ (Function.swap X ω) ∂μ =
        ∫ ω, ψ (permutePrefix n ρ (Function.swap X ω)) ∂μ := by
    -- Compare the two integrals through equality in law of the full sequence maps.
    exact
      (hX.identDistrib_permutePrefix n ρ).comp hψ_meas |>.integral_eq
  have hleft :
      (fun ω ↦ ψ (Function.swap X ω)) = A.indicator (fun ω ↦ φ (Function.swap X ω)) := by
    funext ω
    by_cases hω : Function.swap X ω ∈ B
    · simp [ψ, hA_eq, hω]
    · simp [ψ, hA_eq, hω]
  have hright :
      (fun ω ↦ ψ (permutePrefix n ρ (Function.swap X ω))) =
        A.indicator (fun ω ↦ φ (permutePrefix n ρ (Function.swap X ω))) := by
    funext ω
    have hmem : permutePrefix n ρ (Function.swap X ω) ∈ B ↔ Function.swap X ω ∈ B := by
      exact Set.ext_iff.mp (hB_symm ρ) (Function.swap X ω)
    by_cases hω : Function.swap X ω ∈ B
    · have hperm : permutePrefix n ρ (Function.swap X ω) ∈ B := hmem.mpr hω
      simp [ψ, hA_eq, hω, hperm]
    · have hperm : permutePrefix n ρ (Function.swap X ω) ∉ B := fun h ↦ hω (hmem.mp h)
      simp [ψ, hA_eq, hω, hperm]
  -- Rewrite the whole-space indicator integrals as the desired set integrals on `A`.
  calc
    ∫ ω in A, φ (Function.swap X ω) ∂μ = ∫ ω, ψ (Function.swap X ω) ∂μ := by
      rw [hleft, MeasureTheory.integral_indicator hA_meas]
    _ = ∫ ω, ψ (permutePrefix n ρ (Function.swap X ω)) ∂μ := hψ_int
    _ = ∫ ω in A, φ (permutePrefix n ρ (Function.swap X ω)) ∂μ := by
      rw [hright, MeasureTheory.integral_indicator hA_meas]

/-- For an exchangeable sequence of measurable random variables under a finite measure, the
conditional expectation of a measurable integrable sequence functional given the
`n`-exchangeable sigma-algebra equals almost surely the average over all permutations of the
first `n` coordinates, with weight `1 / n!` per permutation. -/
theorem IsExchangeable.condExp_eq_prefix_permutation_average [IsFiniteMeasure μ]
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n)) (hφ_meas : Measurable φ)
    (hφ_int : Integrable (φ ∘ Function.swap X) μ) (n : ℕ) :
    μ[φ ∘ Function.swap X | nExchangeableSigmaAlgebra (Function.swap X) n] =ᵐ[μ]
      exchangeableAverage n φ ∘ Function.swap X := by
  have hswap_meas : Measurable (Function.swap X) := by
    -- Measurability into the countable product is coordinatewise measurability.
    rw [measurable_pi_iff]
    intro i
    simpa [Function.swap] using hX_meas i
  have hm :
      nExchangeableSigmaAlgebra (Function.swap X) n ≤ (inferInstance : MeasurableSpace Ω) :=
    nExchangeableSigmaAlgebra_le hswap_meas n
  let g : Equiv.Perm (Fin n) → Ω → ℝ :=
    fun ρ ω ↦ φ (permutePrefix n ρ (Function.swap X ω))
  have hg_int : ∀ ρ : Equiv.Perm (Fin n), Integrable (g ρ) μ := by
    intro ρ
    -- Every permutation summand has the same distribution as the original functional.
    exact
      (hX.identDistrib_permutePrefix n ρ).comp hφ_meas |>.integrable_snd
        hφ_int
  have hsum_int : Integrable (fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω) μ := by
    simpa [g] using
      (MeasureTheory.integrable_finsetSum
        (Finset.univ : Finset (Equiv.Perm (Fin n))) fun ρ hρ ↦ hg_int ρ)
  have havg_int : Integrable (exchangeableAverage n φ ∘ Function.swap X) μ := by
    change Integrable (fun ω ↦ (∑ ρ : Equiv.Perm (Fin n), g ρ ω) / (Nat.factorial n : ℝ)) μ
    exact hsum_int.div_const (Nat.factorial n : ℝ)
  have havg_meas :
      AEStronglyMeasurable[nExchangeableSigmaAlgebra (Function.swap X) n]
        (exchangeableAverage n φ ∘ Function.swap X) μ :=
    (measurable_exchangeableAverage_nExchangeableSigmaAlgebra (Function.swap X) hφ_meas n).aestronglyMeasurable
  have hfactorial_ne_zero : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  refine
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
      (fun s hs hs_fin ↦ havg_int.integrableOn)
      (fun s hs hs_fin ↦ by
        have hsum_eq :
            ∫ ω in s, (∑ ρ : Equiv.Perm (Fin n), g ρ ω : ℝ) ∂μ =
              ∑ ρ : Equiv.Perm (Fin n), ∫ ω in s, g ρ ω ∂μ := by
          simpa [g] using
            (MeasureTheory.integral_finsetSum
              (Finset.univ : Finset (Equiv.Perm (Fin n)))
              fun ρ hρ ↦ (hg_int ρ).integrableOn)
        have hperm_sum :
            (∑ ρ : Equiv.Perm (Fin n), ∫ ω in s, g ρ ω ∂μ) =
              ∑ ρ : Equiv.Perm (Fin n), ∫ ω in s, φ (Function.swap X ω) ∂μ := by
          refine Finset.sum_congr rfl ?_
          intro ρ hρ
          exact
            (setIntegral_eq_on_nExchangeable_event_of_isExchangeable
              hX hswap_meas hφ_meas n ρ hs).symm
        calc
          ∫ ω in s, exchangeableAverage n φ (Function.swap X ω) ∂μ =
              ∫ ω in s, ((∑ ρ : Equiv.Perm (Fin n), g ρ ω : ℝ) / Nat.factorial n) ∂μ := by
                simp [exchangeableAverage, g]
          _ = (∫ ω in s, (∑ ρ : Equiv.Perm (Fin n), g ρ ω : ℝ) ∂μ) / Nat.factorial n := by
                exact MeasureTheory.integral_div (μ := μ.restrict s) (Nat.factorial n : ℝ)
                  (fun ω ↦ ∑ ρ : Equiv.Perm (Fin n), g ρ ω)
          _ = (∑ ρ : Equiv.Perm (Fin n), ∫ ω in s, g ρ ω ∂μ) / Nat.factorial n := by
                rw [hsum_eq]
          _ = (∑ ρ : Equiv.Perm (Fin n), ∫ ω in s, φ (Function.swap X ω) ∂μ) /
                Nat.factorial n := by
                rw [hperm_sum]
          _ = ∫ ω in s, φ (Function.swap X ω) ∂μ := by
                simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, hfactorial_ne_zero])
      havg_meas).symm

variable [IsProbabilityMeasure μ]

/-- For an exchangeable sequence of measurable random variables on a probability space, the
conditional expectation of a measurable integrable sequence functional with respect to the
`n`-exchangeable sigma-algebra is unchanged almost surely by permuting the first `n` coordinates. -/
theorem condExp_eq_condExp_permuteFirst_of_isExchangeable
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n)) (hφ_meas : Measurable φ)
    (hφ_int : Integrable (φ ∘ Function.swap X) μ) (n : ℕ)
    (ρ : Equiv.Perm (Fin n)) :
    μ[φ ∘ Function.swap X | nExchangeableSigmaAlgebra (Function.swap X) n] =ᵐ[μ]
      μ[φ ∘ permutePrefix n ρ ∘ Function.swap X |
        nExchangeableSigmaAlgebra (Function.swap X) n] := by
  have hswap_meas : Measurable (Function.swap X) := by
    -- Measurability into the countable product is coordinatewise measurability.
    rw [measurable_pi_iff]
    intro i
    simpa [Function.swap] using hX_meas i
  have hm :
      nExchangeableSigmaAlgebra (Function.swap X) n ≤ (inferInstance : MeasurableSpace Ω) :=
    nExchangeableSigmaAlgebra_le hswap_meas n
  have hperm_int :
      Integrable (φ ∘ permutePrefix n ρ ∘ Function.swap X) μ := by
    -- The permuted functional has the same law as the original one.
    exact
      (hX.identDistrib_permutePrefix n ρ).comp hφ_meas |>.integrable_snd
        hφ_int
  -- The conditional expectations agree by uniqueness from the set integrals.
  refine
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm hφ_int
      (fun s hs hs_fin ↦ by
        exact
          (MeasureTheory.integrable_condExp
            : Integrable
                (μ[φ ∘ permutePrefix n ρ ∘ Function.swap X |
                  nExchangeableSigmaAlgebra (Function.swap X) n])
                μ).integrableOn)
      (fun s hs hs_fin ↦ by
        calc
          ∫ ω in s,
              μ[φ ∘ permutePrefix n ρ ∘ Function.swap X |
                nExchangeableSigmaAlgebra (Function.swap X) n] ω ∂μ =
              ∫ ω in s, φ (permutePrefix n ρ (Function.swap X ω)) ∂μ := by
                simpa [Function.comp] using
                  (MeasureTheory.setIntegral_condExp
                    hm hperm_int hs)
          _ = ∫ ω in s, φ (Function.swap X ω) ∂μ := by
                symm
                exact setIntegral_eq_on_nExchangeable_event_of_isExchangeable
                  hX hswap_meas hφ_meas n ρ hs
      ) (MeasureTheory.stronglyMeasurable_condExp
          : StronglyMeasurable[nExchangeableSigmaAlgebra (Function.swap X) n]
              (μ[φ ∘ permutePrefix n ρ ∘ Function.swap X |
                nExchangeableSigmaAlgebra (Function.swap X) n])).aestronglyMeasurable).symm

/-- For an exchangeable sequence of measurable random variables on a probability space, the
conditional expectation of a measurable integrable sequence functional given the
`n`-exchangeable sigma-algebra equals almost surely the average over all permutations of the
first `n` coordinates, with weight `1 / n!` per permutation. -/
theorem condExp_eq_exchangeableAverage_of_isExchangeable
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n)) (hφ_meas : Measurable φ)
    (hφ_int : Integrable (φ ∘ Function.swap X) μ) (n : ℕ) :
    μ[φ ∘ Function.swap X | nExchangeableSigmaAlgebra (Function.swap X) n] =ᵐ[μ]
      exchangeableAverage n φ ∘ Function.swap X :=
  hX.condExp_eq_prefix_permutation_average hX_meas hφ_meas hφ_int n

/-- For an exchangeable real sequence with measurable coordinates and integrable zeroth
coordinate, the conditional expectation of that coordinate given the `n`-exchangeable
sigma-algebra equals the empirical mean of the first `n` coordinates almost surely, for
every positive `n`. In the permutation average of evaluation at zero, each of the first
`n` coordinates occurs equally often. -/
theorem IsExchangeable.condExp_zero_eq_prefix_average {X : ℕ → Ω → ℝ}
    (hX : IsExchangeable X μ) (hX_meas : ∀ n, Measurable (X n))
    (hX0 : Integrable (X 0) μ) (n : ℕ+) :
    μ[X 0 | nExchangeableSigmaAlgebra (Function.swap X) (n : ℕ)] =ᵐ[μ]
      fun ω ↦ (∑ i : Fin (n : ℕ), X i ω) / (n : ℝ) := by
  have h :=
    condExp_eq_exchangeableAverage_of_isExchangeable (φ := fun x : ℕ → ℝ ↦ x 0)
      hX hX_meas (measurable_pi_apply 0) hX0 (n : ℕ)
  rw [exchangeableAverage_apply_zero n] at h
  exact h
