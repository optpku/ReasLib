/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Exchangeability.ConditionalExpectation
public import ReasLib.Probability.Martingale.Basic

/-!
# Backward martingales of exchangeable averages

The sigma-algebras of events invariant under permutations of progressively
longer prefixes form a filtration indexed by the reverse order on the
natural numbers. The prefix averages of a measurable exchangeable real
sequence with integrable first coordinate form a martingale in this reversed
time, both for the exchangeable filtration and for the natural filtration
of the averages.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory OrderDual ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

/-- The backward empirical-mean process at reversed time `n` is the zero-based Cesàro
average through coordinate `ofDual n`. -/
noncomputable abbrev backwardCesaroAverage (X : ℕ → Ω → ℝ) : ℕᵒᵈ → Ω → ℝ :=
  fun n ↦ Cesaro.prefixAverage X (ofDual n)

/-- Allowing permutations of a longer prefix decreases the exchangeable sigma-algebra,
so the finite stages are monotone in reversed time. -/
private theorem exchangeableBackwardStage_mono (X : ℕ → Ω → ℝ) :
    Monotone fun n : ℕᵒᵈ ↦ nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1) := by
  intro i j hij
  exact nExchangeableSigmaAlgebra_antitone (X := Function.swap X)
    (Nat.succ_le_succ (show ofDual j ≤ ofDual i from hij))

variable [MeasurableSpace Ω]

/-- Coordinatewise measurability gives measurability of the sample map into sequence space. -/
private theorem measurable_processSwap {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) : Measurable (Function.swap X) := by
  rw [measurable_pi_iff]
  exact hX_meas

/-- The pullback of a finite exchangeable stage lies in the ambient sigma-algebra
when all coordinates are measurable. -/
private theorem exchangeableBackwardStage_le (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕᵒᵈ) :
    nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1) ≤ ‹MeasurableSpace Ω› :=
  nExchangeableSigmaAlgebra_le (measurable_processSwap hX_meas) (ofDual n + 1)

/-- For a real sequence with measurable coordinates, the backward exchangeable filtration
at reversed time `n` is the `(ofDual n + 1)`-exchangeable sigma-algebra. -/
abbrev exchangeableBackwardFiltration (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, Measurable (X n)) : Filtration ℕᵒᵈ ‹MeasurableSpace Ω› where
  seq n := nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1)
  mono' := by exact exchangeableBackwardStage_mono X
  le' := by exact exchangeableBackwardStage_le X hX_meas

/-- At reversed time `n`, the backward exchangeable filtration is the sigma-algebra
invariant under permutations of the first `ofDual n + 1` coordinates, pulled back
along the sample-sequence map. -/
theorem exchangeableBackwardFiltration_apply (X : ℕ → Ω → ℝ)
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕᵒᵈ) :
    exchangeableBackwardFiltration X hX_meas n =
      nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1) := rfl

/-- If every coordinate is measurable, the backward empirical-mean process is strongly
measurable at every reversed time. -/
theorem stronglyMeasurable_backwardCesaroAverage {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕᵒᵈ) :
    StronglyMeasurable (backwardCesaroAverage X n) := by
  change StronglyMeasurable (Cesaro.prefixAverage X (ofDual n))
  rw [Cesaro.prefixAverage_def]
  have hsum : Measurable (fun ω ↦ ∑ i ∈ Finset.range (ofDual n + 1), X i ω) :=
    Finset.measurable_sum (Finset.range (ofDual n + 1)) (fun i _ ↦ hX_meas i)
  exact (measurable_const.mul hsum).stronglyMeasurable

/-- The backward empirical mean is strongly measurable with respect to its own finite
exchangeable stage. -/
private theorem backwardCesaroAverage_stageStronglyMeasurable {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕᵒᵈ) :
    StronglyMeasurable[(exchangeableBackwardFiltration X hX_meas) n]
      (backwardCesaroAverage X n) := by
  change StronglyMeasurable[nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1)]
    (Cesaro.prefixAverage X (ofDual n))
  rw [← exchangeableAverage_zero_comp_swap_eq_prefixAverage]
  exact (measurable_exchangeableAverage_nExchangeableSigmaAlgebra
    (Function.swap X) (measurable_pi_apply 0) (ofDual n + 1)).stronglyMeasurable

/-- For a measurable exchangeable sequence with integrable zeroth coordinate, each backward
empirical mean equals the conditional expectation of that coordinate given the corresponding
finite exchangeable stage almost surely. -/
private theorem backwardCesaroAverage_aeEq_condExpZero {X : ℕ → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsExchangeable X μ)
    (hX_meas : ∀ n, Measurable (X n))
    (hX_int : Integrable (X 0) μ) (n : ℕᵒᵈ) :
    backwardCesaroAverage X n =ᵐ[μ] μ[X 0 | exchangeableBackwardFiltration X hX_meas n] := by
  change Cesaro.prefixAverage X (ofDual n) =ᵐ[μ]
    μ[X 0 | nExchangeableSigmaAlgebra (Function.swap X) (ofDual n + 1)]
  symm
  refine (hX.condExp_zero_eq_prefix_average hX_meas hX_int
    ⟨ofDual n + 1, Nat.succ_pos _⟩).trans ?_
  apply Filter.EventuallyEq.of_eq
  rw [Cesaro.prefixAverage_def]
  funext ω
  change (∑ i : Fin (ofDual n + 1), X i ω) / ((ofDual n + 1 : ℕ) : ℝ) =
    ((ofDual n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (ofDual n + 1), X i ω
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X i ω), div_eq_mul_inv, mul_comm]

end ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For an exchangeable real sequence with measurable coordinates and integrable first
coordinate, the backward empirical means form a martingale for the backward exchangeable
filtration. -/
theorem IsExchangeable.martingale_backwardCesaroAverage {X : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μ] (hX : IsExchangeable X μ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_int : Integrable (X 0) μ) :
    Martingale (backwardCesaroAverage X) (exchangeableBackwardFiltration X hX_meas) μ := by
  refine ⟨backwardCesaroAverage_stageStronglyMeasurable hX_meas, ?_⟩
  intro i j hij
  -- Express both stages as conditional expectations of the first coordinate and use the tower.
  calc
    μ[backwardCesaroAverage X j | exchangeableBackwardFiltration X hX_meas i]
      =ᵐ[μ] μ[μ[X 0 | exchangeableBackwardFiltration X hX_meas j] |
          exchangeableBackwardFiltration X hX_meas i] :=
            condExp_congr_ae (backwardCesaroAverage_aeEq_condExpZero hX hX_meas hX_int j)
    _ =ᵐ[μ] μ[X 0 | exchangeableBackwardFiltration X hX_meas i] :=
          condExp_condExp_of_le ((exchangeableBackwardFiltration X hX_meas).mono hij)
            ((exchangeableBackwardFiltration X hX_meas).le j)
    _ =ᵐ[μ] backwardCesaroAverage X i :=
          (backwardCesaroAverage_aeEq_condExpZero hX hX_meas hX_int i).symm

/-- For an exchangeable real sequence with measurable coordinates and integrable first
coordinate, the backward empirical means form a martingale for their own natural filtration. -/
theorem IsExchangeable.martingale_backwardCesaroAverage_natural {X : ℕ → Ω → ℝ}
    [IsProbabilityMeasure μ] (hX : IsExchangeable X μ)
    (hX_meas : ∀ n, Measurable (X n)) (hX_int : Integrable (X 0) μ) :
    Martingale (backwardCesaroAverage X)
      (Filtration.natural (backwardCesaroAverage X) (stronglyMeasurable_backwardCesaroAverage hX_meas))
      μ :=
  martingale_natural_filtration (hX.martingale_backwardCesaroAverage hX_meas hX_int)
