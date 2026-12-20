/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import ReasLib.Analysis.SpecialFunctions.Pow
public import ReasLib.Probability.RandomVariableArray

/-!
# Lindeberg and Lyapunov conditions

For a centered real array, the Lindeberg condition requires square-integrable
entries and vanishing row sums of truncated second moments, normalized by the
row-sum variance. At each positive threshold the truncation retains entries
whose absolute value is at least that threshold times the row standard deviation.
The Lyapunov condition instead uses normalized absolute moments of order
`2 + δ` for some `δ > 0`.

The module bounds the Lindeberg quantity by the Lyapunov quantity times
`ε^(-δ)` and proves that the Lyapunov condition implies the Lindeberg condition.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

namespace RealRandomVariableArray

/-- The Lindeberg quantity `Lₙ(ε)` attached to the `n`-th row of a real random-variable array. -/
@[expose] def lindebergFunction (A : RealRandomVariableArray Ω) (μ : Measure Ω) (ε : ℝ) (n : ℕ) : ℝ :=
  (Var[A.rowSum n; μ])⁻¹ *
    ∑ i : Fin (A.rowLength n),
      μ[Set.indicator
        {ω | ε ^ 2 * Var[A.rowSum n; μ] < (A n i ω) ^ 2}
        (fun ω ↦ (A n i ω) ^ 2)]

-- Proof sketch: unfold `lindebergFunction`; this is exactly the defining normalized truncated
-- second-moment sum.
/-- The Lindeberg quantity is the variance-normalized sum of the truncated second moments in the
`n`-th row. -/
theorem lindebergFunction_def (A : RealRandomVariableArray Ω) (μ : Measure Ω) (ε : ℝ) (n : ℕ) :
    A.lindebergFunction μ ε n =
      (Var[A.rowSum n; μ])⁻¹ *
        ∑ i : Fin (A.rowLength n),
          μ[Set.indicator
            {ω | ε ^ 2 * Var[A.rowSum n; μ] < (A n i ω) ^ 2}
            (fun ω ↦ (A n i ω) ^ 2)] := rfl

/-- The Lyapunov quantity attached to the `n`-th row and exponent `δ` of a real random-variable
array. The sum of absolute `(2 + δ)`-moments uses extended integrals, which allow infinite
moments, and is normalized by the row-sum variance to the power `1 + δ / 2`. -/
@[expose] def lyapunovFunction (A : RealRandomVariableArray Ω) (μ : Measure Ω)
    (δ : ℝ) (n : ℕ) : ENNReal :=
  (ENNReal.ofReal (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2)))⁻¹ *
    ∑ i : Fin (A.rowLength n),
      ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ

-- Proof sketch: unfold `lyapunovFunction`; this is exactly the defining normalized
-- `(2 + δ)`-moment sum in its extended-real form.
/-- The Lyapunov quantity is the variance-normalized sum of the absolute `(2 + δ)`-moments in the
`n`-th row, expressed as extended moments. -/
theorem lyapunovFunction_def (A : RealRandomVariableArray Ω) (μ : Measure Ω) (δ : ℝ) (n : ℕ) :
    A.lyapunovFunction μ δ n =
      (ENNReal.ofReal (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2)))⁻¹ *
        ∑ i : Fin (A.rowLength n),
          ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := rfl

/-- A real random-variable array satisfies the Lindeberg condition if it is centered, its entries
are square-integrable, and the normalized truncated second-moment quantities `Lₙ(ε)` tend to `0`
for every `ε > 0`. -/
class SatisfiesLindebergCondition
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Prop extends A.IsCentered μ where
  memLp_two : ∀ n i, MemLp (A n i) 2 μ
  lindeberg_tendsto :
    ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun n ↦ A.lindebergFunction μ ε n) atTop (nhds 0)

/-- A real random-variable array satisfies the Lyapunov condition if it is centered and there is
a `δ > 0` such that every entry has finite absolute moment of order `2 + δ` and the normalized
absolute `(2 + δ)`-moment quantities tend to `0`. -/
class SatisfiesLyapunovCondition
    (A : RealRandomVariableArray Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Prop extends A.IsCentered μ where
  exists_delta :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ n i, MemLp (A n i) (ENNReal.ofReal (2 + δ)) μ) ∧
      Tendsto (fun n ↦ A.lyapunovFunction μ δ n) atTop (nhds 0)

/-- Under a probability measure, the Lindeberg quantity on a row with zero row-sum variance
vanishes because the real inverse of the variance is zero. -/
lemma lindebergFunction_eq_zero_of_rowSum_variance_eq_zero
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℝ} {n : ℕ} (hVar : Var[A.rowSum n; μ] = 0) :
    A.lindebergFunction μ ε n = 0 := by
  -- Proof comment: unfold the normalization and use `0⁻¹ = 0`.
  simp [RealRandomVariableArray.lindebergFunction_def, hVar]

/-- For a square-integrable real random-variable array and positive `ε` and `δ`, the Lindeberg
quantity at threshold `ε`, viewed in `ENNReal`, is bounded by `ε ^ (-δ)` times the normalized
Lyapunov quantity of order `2 + δ` on the same row. -/
lemma ofReal_lindebergFunction_le_mul_lyapunovFunction
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hSq : ∀ n i, MemLp (A n i) 2 μ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (n : ℕ) :
    ENNReal.ofReal (A.lindebergFunction μ ε n) ≤
      ENNReal.ofReal (ε ^ (-δ)) * A.lyapunovFunction μ δ n := by
  by_cases hVar : Var[A.rowSum n; μ] = 0
  · -- Proof comment: the degenerate row is zero on the left, so the comparison is immediate.
    rw [lindebergFunction_eq_zero_of_rowSum_variance_eq_zero hVar]
    simp
  have hv : 0 < Var[A.rowSum n; μ] := by
    exact lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) (Ne.symm hVar)
  let s : Fin (A.rowLength n) → Set Ω :=
    fun i ↦ {ω | ε ^ 2 * Var[A.rowSum n; μ] < (A n i ω) ^ 2}
  let c : ℝ := ε ^ (-δ) * (Real.rpow (Var[A.rowSum n; μ]) (δ / 2))⁻¹
  have hc_nonneg : 0 ≤ c := by
    exact mul_nonneg (Real.rpow_nonneg hε.le _) (inv_nonneg.2 (Real.rpow_nonneg hv.le _))
  have hs : ∀ i : Fin (A.rowLength n), MeasurableSet (s i) := by
    intro i
    -- Proof comment: the truncation event is measurable because each row entry is measurable.
    dsimp [s]
    exact measurableSet_lt measurable_const ((A.measurable_entry n i).pow_const 2)
  have hterm_nonneg :
      ∀ i : Fin (A.rowLength n),
        0 ≤ μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)] := by
    intro i
    -- Proof comment: every truncated square integrand is pointwise nonnegative.
    refine integral_nonneg ?_
    intro ω
    by_cases hω : ω ∈ s i
    · rw [Pi.zero_apply, Set.indicator_of_mem hω]
      exact sq_nonneg (A n i ω)
    · rw [Pi.zero_apply, Set.indicator_of_notMem hω]
  have hterm_le :
      ∀ i : Fin (A.rowLength n),
        ENNReal.ofReal (μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)]) ≤
          ENNReal.ofReal c *
            ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
    intro i
    have hInt : Integrable (Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)) μ := by
      exact ((hSq n i).integrable_sq).indicator (hs i)
    have hNonneg : 0 ≤ᵐ[μ] Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2) := by
      exact Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ s i
        · rw [Pi.zero_apply, Set.indicator_of_mem hω]
          exact sq_nonneg (A n i ω)
        · rw [Pi.zero_apply, Set.indicator_of_notMem hω]
    calc
      ENNReal.ofReal (μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)]) =
          ∫⁻ ω, ENNReal.ofReal (Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2) ω) ∂μ := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (c * Real.rpow |A n i ω| (2 + δ)) ∂μ := by
        -- Proof comment: compare the integrands pointwise using the scalar truncation estimate.
        refine lintegral_mono_ae ?_
        filter_upwards with ω
        by_cases hω : ω ∈ s i
        · rw [Set.indicator_of_mem hω]
          exact ENNReal.ofReal_le_ofReal
            (Real.sq_le_mul_rpow_abs_of_lt_scaled_sq hε hδ hv hω)
        · rw [Set.indicator_of_notMem hω, ENNReal.ofReal_zero]
          exact bot_le
      _ = ENNReal.ofReal c *
          ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
        simp_rw [ENNReal.ofReal_mul hc_nonneg]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum_le :
      ∑ i : Fin (A.rowLength n),
          ENNReal.ofReal (μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)]) ≤
        ENNReal.ofReal c *
          ∑ i : Fin (A.rowLength n),
            ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
    calc
      ∑ i : Fin (A.rowLength n),
          ENNReal.ofReal (μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)]) ≤
          ∑ i : Fin (A.rowLength n),
            ENNReal.ofReal c *
              ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ENNReal.ofReal c *
          ∑ i : Fin (A.rowLength n),
            ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
        rw [Finset.mul_sum]
  have hconst :
      ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹) * ENNReal.ofReal c =
        ENNReal.ofReal (ε ^ (-δ)) *
          (ENNReal.ofReal (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2)))⁻¹ := by
    have hconstReal :
        (Var[A.rowSum n; μ])⁻¹ * c =
          ε ^ (-δ) * (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2))⁻¹ := by
      have hvpow :
          (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2))⁻¹ =
            (Var[A.rowSum n; μ])⁻¹ * (Real.rpow (Var[A.rowSum n; μ]) (δ / 2))⁻¹ := by
        have hpowfactor :
            Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2) =
              Var[A.rowSum n; μ] * Real.rpow (Var[A.rowSum n; μ]) (δ / 2) := by
          simpa [Real.rpow_one] using
            (Real.rpow_add hv (1 : ℝ) (δ / 2))
        rw [hpowfactor, mul_inv_rev]
        simp [mul_comm]
      calc
        (Var[A.rowSum n; μ])⁻¹ * c =
            ε ^ (-δ) *
              ((Var[A.rowSum n; μ])⁻¹ *
                (Real.rpow (Var[A.rowSum n; μ]) (δ / 2))⁻¹) := by
          simp [c, mul_left_comm]
        _ = ε ^ (-δ) * (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2))⁻¹ := by
          rw [hvpow]
    calc
      ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹) * ENNReal.ofReal c =
          ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹ * c) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hv.le)]
      _ = ENNReal.ofReal (ε ^ (-δ) * (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2))⁻¹) := by
        rw [hconstReal]
      _ = ENNReal.ofReal (ε ^ (-δ)) *
          (ENNReal.ofReal (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2)))⁻¹ := by
        have hεneg_nonneg : 0 ≤ ε ^ (-δ) := Real.rpow_nonneg hε.le _
        have hrpow_pos : 0 < Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2) := by
          exact Real.rpow_pos_of_pos hv _
        rw [ENNReal.ofReal_mul hεneg_nonneg, ENNReal.ofReal_inv_of_pos hrpow_pos]
  calc
    ENNReal.ofReal (A.lindebergFunction μ ε n) =
        ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹) *
          ∑ i : Fin (A.rowLength n),
            ENNReal.ofReal (μ[Set.indicator (s i) (fun ω ↦ (A n i ω) ^ 2)]) := by
      rw [RealRandomVariableArray.lindebergFunction_def, ENNReal.ofReal_mul (inv_nonneg.2 hv.le)]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hterm_nonneg i)]
    _ ≤ ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹) *
        (ENNReal.ofReal c *
          ∑ i : Fin (A.rowLength n),
            ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ) := by
      exact mul_le_mul_right hsum_le _
    _ = (ENNReal.ofReal ((Var[A.rowSum n; μ])⁻¹) * ENNReal.ofReal c) *
        ∑ i : Fin (A.rowLength n),
          ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ := by
      rw [mul_assoc]
    _ = ENNReal.ofReal (ε ^ (-δ)) *
        ((ENNReal.ofReal (Real.rpow (Var[A.rowSum n; μ]) (1 + δ / 2)))⁻¹ *
          ∑ i : Fin (A.rowLength n),
            ∫⁻ ω, ENNReal.ofReal (Real.rpow |A n i ω| (2 + δ)) ∂μ) := by
      rw [hconst, mul_assoc]
    _ = ENNReal.ofReal (ε ^ (-δ)) * A.lyapunovFunction μ δ n := by
      rw [RealRandomVariableArray.lyapunovFunction_def]

namespace SatisfiesLyapunovCondition

/-- The Lyapunov condition carries rowwise finite `(2 + δ)`-moments for one exponent `δ > 0`. -/
theorem exists_finite_moment
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : RealRandomVariableArray.SatisfiesLyapunovCondition A μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n i, MemLp (A n i) (ENNReal.ofReal (2 + δ)) μ := by
  rcases hA.exists_delta with ⟨δ, hδ, hMoment, _⟩
  exact ⟨δ, hδ, hMoment⟩

/-- In a probability space, the finite `(2 + δ)`-moment from the Lyapunov condition implies the
square-integrability of every entry. -/
theorem memLp_two
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : RealRandomVariableArray.SatisfiesLyapunovCondition A μ)
    (n : ℕ) (i : Fin (A.rowLength n)) :
    MemLp (A n i) 2 μ := by
  rcases hA.exists_finite_moment with ⟨δ, hδ, hMoment⟩
  refine (hMoment n i).mono_exponent ?_
  simpa using ENNReal.ofReal_le_ofReal (show (2 : ℝ) ≤ 2 + δ from le_add_of_nonneg_right hδ.le)

/-- A real random-variable array satisfying the Lyapunov condition under a probability measure
also satisfies the Lindeberg condition. The finite higher moment gives entrywise square
integrability, and the rowwise bound gives convergence of the truncated second moments. -/
theorem satisfiesLindebergCondition
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : A.SatisfiesLyapunovCondition μ) :
    A.SatisfiesLindebergCondition μ := by
  rcases hA.exists_delta with ⟨δ, hδ, _, hLyap⟩
  refine
    { toIsCentered := hA.toIsCentered
      memLp_two := hA.memLp_two
      lindeberg_tendsto := ?_ }
  intro ε hε
  let u : ℕ → ENNReal := fun n ↦ ENNReal.ofReal (A.lindebergFunction μ ε n)
  have hLindeberg_nonneg : ∀ n : ℕ, 0 ≤ A.lindebergFunction μ ε n := by
    intro n
    -- Proof comment: the Lindeberg quantity is a nonnegative normalization of nonnegative terms.
    rw [RealRandomVariableArray.lindebergFunction_def]
    refine mul_nonneg (inv_nonneg.2 (ProbabilityTheory.variance_nonneg _ _)) ?_
    refine Finset.sum_nonneg fun i _ ↦ ?_
    refine integral_nonneg ?_
    intro ω
    by_cases hω : ω ∈ {ω | ε ^ 2 * Var[A.rowSum n; μ] < (A n i ω) ^ 2}
    · rw [Pi.zero_apply, Set.indicator_of_mem hω]
      exact sq_nonneg (A n i ω)
    · rw [Pi.zero_apply, Set.indicator_of_notMem hω]
  have hu_le :
      ∀ n : ℕ, u n ≤ ENNReal.ofReal (ε ^ (-δ)) * A.lyapunovFunction μ δ n := by
    intro n
    -- Proof comment: this is the rowwise comparison proved above.
    simpa [u] using
      ofReal_lindebergFunction_le_mul_lyapunovFunction hA.memLp_two hε hδ n
  have hscaled :
      Tendsto (fun n ↦ ENNReal.ofReal (ε ^ (-δ)) * A.lyapunovFunction μ δ n) atTop (nhds 0) := by
    -- Proof comment: multiply the Lyapunov convergence by the fixed scalar `ε ^ (-δ)`.
    simpa using
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (ε ^ (-δ))) hLyap
        (Or.inr ENNReal.ofReal_ne_top))
  have hu_tendsto : Tendsto u atTop (nhds 0) := by
    -- Proof comment: squeeze `u` between `0` and the scaled Lyapunov sequence.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscaled ?_ ?_
    · intro n
      simp [u]
    · intro n
      exact hu_le n
  have hu_finite : ∀ n : ℕ, u n ≠ ⊤ := by
    intro n
    simp [u]
  -- Proof comment: `u n = ofReal (Lₙ(ε))`, so converting back to `ℝ` recovers the desired limit.
  simpa only [u, ENNReal.toReal_ofReal (hLindeberg_nonneg _)] using
    (ENNReal.tendsto_toReal_zero_iff hu_finite).2 hu_tendsto

/-- The Lyapunov condition supplies the Lindeberg condition for the same array and probability
measure. -/
instance instSatisfiesLindebergCondition
    {A : RealRandomVariableArray Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [hA : A.SatisfiesLyapunovCondition μ] : A.SatisfiesLindebergCondition μ :=
  hA.satisfiesLindebergCondition

end SatisfiesLyapunovCondition

end RealRandomVariableArray
