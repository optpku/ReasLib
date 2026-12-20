/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Probability.Moments.Variance
import ReasLib.Probability.Series.Independent
import ReasLib.Probability.Series.RademacherMenshov

/-!
# Weak and strong laws of large numbers

The weak and strong laws express convergence of centered empirical averages
to zero in probability and almost surely, respectively. This module proves
the weak law for pairwise uncorrelated sequences with bounded variances and
gives strong-law criteria for pairwise independent sequences, identically
distributed observations via truncation, and independent sequences with
summable variances weighted by the reciprocal squares of the indices.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 5 and 11.
-/

@[expose] public section

namespace ProbabilityTheory

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

noncomputable section

/-- The centered partial sum attached to the first `n` terms of a `0`-based real-valued sequence.
-/
def centeredPartialSum (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  partialSum (fun i ω ↦ X i ω - μ[X i]) n

/-- The normalized centered average `\widetilde S_n / n`. -/
def centeredAverage (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ centeredPartialSum μ X n ω / n

/-- For the textbook sequence `X₁, X₂, …`, represented by `fun n ↦ X (n + 1)`, the centered
partial sum is `∑_{i=1}^n (Xᵢ - 𝔼[Xᵢ])`. -/
theorem centeredPartialSum_shift_eq_sum_Icc (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    centeredPartialSum μ (fun k ↦ X (k + 1)) n =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i]) := by
  funext ω
  exact partialSum_textbook_apply (fun i ω ↦ X i ω - μ[X i]) n ω

/-- For the textbook sequence `X₁, X₂, …`, represented by `fun n ↦ X (n + 1)`, the normalized
centered average is `(1 / n) * ∑_{i=1}^n (Xᵢ - 𝔼[Xᵢ])`. -/
theorem centeredAverage_shift_eq_sum_Icc_div (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    centeredAverage μ (fun k ↦ X (k + 1)) n =
      fun ω ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n := by
  -- Proof comment: unfold the normalization and reuse the centered-sum bridge.
  ext ω
  rw [centeredAverage, centeredPartialSum_shift_eq_sum_Icc]

variable (μ : Measure Ω)

/-- A `0`-based Lean sequence `X 0, X 1, …` satisfies the weak law
of large numbers if its terms are integrable and the normalized centered averages converge to `0`
in probability. For the textbook sequence `X₁, X₂, …`, apply this definition to
`fun n ↦ X (n + 1)`. -/
def SatisfiesWeakLaw (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Integrable (X n) μ) ∧
    TendstoInMeasure μ (centeredAverage μ X) atTop 0

/-- A `0`-based Lean sequence `X 0, X 1, …` satisfies the strong
law of large numbers if its terms are integrable and the normalized centered averages converge
almost surely to `0`. For the textbook sequence `X₁, X₂, …`, apply this definition to
`fun n ↦ X (n + 1)`. -/
def SatisfiesStrongLaw (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Integrable (X n) μ) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ centeredAverage μ X n ω) atTop (𝓝 0)

/-- The centered averages of a termwise integrable real sequence on a probability space are
almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_centeredAverage
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_integrable : ∀ n, Integrable (X n) μ) :
    ∀ n, AEStronglyMeasurable (centeredAverage μ X n) μ := by
  intro n
  change AEStronglyMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, (X i ω - μ[X i])) / n) μ
  exact ((integrable_finsetSum (Finset.range n) fun i _ ↦
    (hX_integrable i).sub (integrable_const _)).div_const (n : ℝ)).aestronglyMeasurable

/-- On a probability space, the strong law of large numbers implies the weak law for a real
sequence. Termwise integrability is retained, and almost-sure convergence of the centered averages
to zero gives convergence in measure to zero. -/
theorem weakLaw_of_strongLaw
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) :
    SatisfiesStrongLaw μ X → SatisfiesWeakLaw μ X := by
  rintro ⟨hX_integrable, hX_tendsto⟩
  refine ⟨hX_integrable, MeasureTheory.tendstoInMeasure_of_tendsto_ae ?_ hX_tendsto⟩
  intro n
  exact aestronglyMeasurable_centeredAverage μ hX_integrable n

/-- Every centered empirical average of the square-integrable positive-index terms has expectation
zero. -/
private lemma integral_centered_average_eq_zero
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (h_memLp : ∀ n, MemLp (X (n + 1)) 2 P) (n : ℕ) :
    P[centeredAverage P (fun k ↦ X (k + 1)) n] = 0 := by
  -- Expand the centered average and reduce the claim to vanishing of each centered summand.
  have hterm_int :
      ∀ i ∈ Finset.range n, Integrable (fun ω ↦ X (i + 1) ω - P[X (i + 1)]) P := by
    intro i _
    exact ((h_memLp i).integrable (by simp)).sub (integrable_const _)
  simp only [centeredAverage, centeredPartialSum, partialSum, div_eq_inv_mul]
  rw [integral_const_mul, integral_finsetSum _ hterm_int]
  suffices
      hsum :
        ∑ i ∈ Finset.range n, P[fun ω ↦ X (i + 1) ω - P[X (i + 1)]] = 0 by
    simp [hsum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [integral_sub ((h_memLp i).integrable (by simp)) (integrable_const _)]
  simp

/-- Centering the first `n` positive-index terms preserves their pairwise zero covariances. -/
private lemma pairwise_cov_centered_family_eq_zero
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (h_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (h_uncorr : Pairwise fun i j ↦ cov[X (i + 1), X (j + 1); P] = 0) {n : ℕ} :
    Pairwise fun i j : Fin n ↦
      cov[fun ω ↦ X (i.1 + 1) ω - P[X (i.1 + 1)],
        fun ω ↦ X (j.1 + 1) ω - P[X (j.1 + 1)]; P] = 0 := by
  intro i j hij
  -- Remove the centering constants and appeal to the original pairwise uncorrelatedness hypothesis.
  have hXi_int : Integrable (X (i.1 + 1)) P := (h_memLp i.1).integrable (by simp)
  have hXj_int : Integrable (X (j.1 + 1)) P := (h_memLp j.1).integrable (by simp)
  have hij_nat : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rw [covariance_sub_const_left hXi_int, covariance_sub_const_right hXj_int]
  exact h_uncorr hij_nat

/-- The centered empirical average is the sum of the centered positive-index terms indexed by
`Fin n`, scaled by `1 / n`. -/
private lemma centered_average_eq_fin_sum
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (n : ℕ) :
    centeredAverage P (fun k ↦ X (k + 1)) n =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, (X (i.1 + 1) ω - P[X (i.1 + 1)]) := by
  ext ω
  have hsum_eq :
      (∑ i : Fin n, (X (i.1 + 1) ω - P[X (i.1 + 1)])) =
        ∑ i ∈ Finset.range n, (X (i + 1) ω - P[X (i + 1)]) := by
    symm
    rw [Finset.sum_range]
  rw [centeredAverage, centeredPartialSum, partialSum, div_eq_mul_inv, ← hsum_eq]
  simp [one_div, mul_comm]

/-- For pairwise uncorrelated, square-integrable positive-index terms with bounded variances,
Bienaymé's formula bounds the variance of the centered empirical average by the supremum of the
term variances divided by the positive sample size. -/
private lemma variance_centered_average_le_sSup_div
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (h_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (h_uncorr : Pairwise fun i j ↦ cov[X (i + 1), X (j + 1); P] = 0)
    (h_var_bdd : BddAbove (Set.range fun n : ℕ ↦ Var[X (n + 1); P])) {n : ℕ} (hn : 0 < n) :
    Var[centeredAverage P (fun k ↦ X (k + 1)) n; P] ≤
      sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (n : ℝ) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X (i.1 + 1) ω - P[X (i.1 + 1)]
  have hY_memLp : ∀ i, MemLp (Y i) 2 P := by
    intro i
    exact (h_memLp i.1).sub (memLp_const _)
  have hY_uncorr : Pairwise fun i j ↦ cov[Y i, Y j; P] = 0 := by
    simpa [Y] using pairwise_cov_centered_family_eq_zero P X h_memLp h_uncorr
  have hsum_var' :
      Var[∑ i, Y i; P] = ∑ i, Var[Y i; P] := by
    simpa using variance_sum_eq_sum_variance_of_pairwise_uncorrelated hY_memLp hY_uncorr
  have hsum_fun : (fun ω ↦ ∑ i, Y i ω) = ∑ i, Y i := by
    ext ω
    simp
  have hsum_var :
      Var[fun ω ↦ ∑ i, Y i ω; P] = ∑ i, Var[Y i; P] := by
    simpa [hsum_fun] using hsum_var'
  have h_average_eq :
      centeredAverage P (fun k ↦ X (k + 1)) n = fun ω ↦ (1 / (n : ℝ)) * ∑ i, Y i ω := by
    simpa [Y] using centered_average_eq_fin_sum P X n
  have hvar_le :
      ∀ i : Fin n, Var[Y i; P] ≤ sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) := by
    intro i
    rw [show Var[Y i; P] = Var[X (i.1 + 1); P] by
      simp [Y, variance_sub_const (h_memLp i.1).aestronglyMeasurable]]
    exact le_csSup h_var_bdd (Set.mem_range_self _)
  have hsum_le :
      ∑ i, Var[Y i; P] ≤ n * sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) := by
    simpa [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i : Fin n ↦ Var[Y i; P])
        (sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P])) (fun i _ ↦ hvar_le i)
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    Var[centeredAverage P (fun k ↦ X (k + 1)) n; P]
        = Var[fun ω ↦ (1 / (n : ℝ)) * ∑ i, Y i ω; P] := by
          rw [h_average_eq]
    _ = (1 / (n : ℝ)) ^ 2 * Var[fun ω ↦ ∑ i, Y i ω; P] := by
          rw [variance_const_mul]
    _ = (1 / (n : ℝ)) ^ 2 * ∑ i, Var[Y i; P] := by
          rw [hsum_var]
    _ ≤ (1 / (n : ℝ)) ^ 2 * (n * sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P])) := by
          gcongr
    _ = sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (n : ℝ) := by
          field_simp [hnR]

/-- For square-integrable, pairwise uncorrelated positive-index terms with variances bounded above,
the probability that the absolute centered empirical average of `n > 0` terms is at least
`ε > 0` is at most `V / (ε² n)`, where `V` is the supremum of the term variances. -/
theorem meas_ge_abs_centeredAverage_le_of_boundedVariance
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (h_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (h_uncorr : Pairwise fun i j ↦ cov[X (i + 1), X (j + 1); P] = 0)
    (h_var_bdd : BddAbove (Set.range fun n : ℕ ↦ Var[X (n + 1); P])) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    P {ω | ε ≤ |centeredAverage P (fun k ↦ X (k + 1)) n ω|} ≤
      ENNReal.ofReal
        (sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (ε ^ 2 * (n : ℝ))) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X (i.1 + 1) ω - P[X (i.1 + 1)]
  have hY_memLp : ∀ i, MemLp (Y i) 2 P := by
    intro i
    exact (h_memLp i.1).sub (memLp_const _)
  have h_average_eq :
      centeredAverage P (fun k ↦ X (k + 1)) n = fun ω ↦ (1 / (n : ℝ)) * ∑ i, Y i ω := by
    simpa [Y] using centered_average_eq_fin_sum P X n
  have h_average_memLp : MemLp (centeredAverage P (fun k ↦ X (k + 1)) n) 2 P := by
    -- Square-integrability is preserved under centering, finite summation, and scaling.
    have hsum_memLp : MemLp (∑ i, Y i) 2 P := by
      exact memLp_finsetSum' Finset.univ (fun i _ ↦ hY_memLp i)
    rw [h_average_eq]
    simpa using hsum_memLp.const_mul (1 / (n : ℝ))
  have hmean_zero : P[centeredAverage P (fun k ↦ X (k + 1)) n] = 0 :=
    integral_centered_average_eq_zero P X h_memLp n
  have hchebyshev :
      P {ω | ε ≤ |centeredAverage P (fun k ↦ X (k + 1)) n ω|} ≤
        ENNReal.ofReal (Var[centeredAverage P (fun k ↦ X (k + 1)) n; P] / ε ^ 2) := by
    simpa only [hmean_zero, sub_zero] using
      meas_ge_le_variance_div_sq h_average_memLp hε
  have hvariance :
      Var[centeredAverage P (fun k ↦ X (k + 1)) n; P] ≤
        sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (n : ℝ) :=
    variance_centered_average_le_sSup_div P X h_memLp h_uncorr h_var_bdd hn
  calc
    P {ω | ε ≤ |centeredAverage P (fun k ↦ X (k + 1)) n ω|} ≤
        ENNReal.ofReal (Var[centeredAverage P (fun k ↦ X (k + 1)) n; P] / ε ^ 2) := hchebyshev
    _ ≤ ENNReal.ofReal
          ((sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (n : ℝ)) / ε ^ 2) := by
            exact ENNReal.ofReal_le_ofReal <|
              div_le_div_of_nonneg_right hvariance (sq_nonneg ε)
    _ = ENNReal.ofReal
          (sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (ε ^ 2 * (n : ℝ))) := by
            congr 1
            field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne', hε.ne']

/-- The positive-index terms of a real sequence satisfy the weak law of large numbers if they
are square-integrable, pairwise uncorrelated, and have variances bounded above. Their centered
empirical averages converge in probability to zero. -/
theorem weakLaw_of_boundedVariance
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (h_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (h_uncorr : Pairwise fun i j ↦ cov[X (i + 1), X (j + 1); P] = 0)
    (h_var_bdd : BddAbove (Set.range fun n : ℕ ↦ Var[X (n + 1); P])) :
    SatisfiesWeakLaw P (fun n ↦ X (n + 1)) := by
  refine ⟨fun n ↦ (h_memLp n).integrable (by simp), ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hshift_bound :
      ∀ n,
        P {ω | ε ≤ ‖centeredAverage P (fun k ↦ X (k + 1)) (n + 1) ω - (0 : ℝ)‖} ≤
        ENNReal.ofReal
          (sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (ε ^ 2 * ((n + 1 : ℕ) : ℝ))) := by
    intro n
    -- Apply the quantitative estimate at a positive sample size.
    simpa [Real.norm_eq_abs] using
      meas_ge_abs_centeredAverage_le_of_boundedVariance
        P X h_memLp h_uncorr h_var_bdd hε (Nat.succ_pos n)
  have hbound_tendsto_real :
      Tendsto
        (fun n : ℕ ↦
          sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (ε ^ 2 * ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
    let C : ℝ := sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / ε ^ 2
    have hbase :
        Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    have hbase_shift :
        Tendsto (fun n : ℕ ↦ C / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 hbase
    convert hbase_shift using 1
    ext n
    dsimp [C]
    have hnR : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hnR, hε.ne']
  have hbound_tendsto :
      Tendsto
        (fun n : ℕ ↦
          ENNReal.ofReal
            (sSup (Set.range fun k : ℕ ↦ Var[X (k + 1); P]) / (ε ^ 2 * ((n + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) :=
    by simpa using ENNReal.tendsto_ofReal hbound_tendsto_real
  have hshift_tendsto :
      Tendsto
        (fun n ↦ P {ω | ε ≤ ‖centeredAverage P (fun k ↦ X (k + 1)) (n + 1) ω - (0 : ℝ)‖})
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
      (Eventually.of_forall fun n ↦ by simp)
      (Eventually.of_forall hshift_bound)
  exact (tendsto_add_atTop_iff_nat 1).1 hshift_tendsto

/-- For positive indices, the centered empirical average of the shifted sequence is the raw
empirical average minus the common mean. -/
theorem centeredAverage_shift_eq_average_sub_mean
    (X : ℕ → Ω → ℝ) (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) μ μ)
    (ω : Ω) {n : ℕ} (hn : 0 < n) :
    centeredAverage μ (fun k ↦ X (k + 1)) n ω =
      (∑ i ∈ Finset.range n, X (i + 1) ω) / n - μ[X 1] := by
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn
  rw [centeredAverage, centeredPartialSum, partialSum_apply, Finset.sum_sub_distrib]
  simp_rw [fun i ↦ (hX_ident i).integral_eq]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hnR]

/-- An almost sure limit statement for the raw empirical averages of the textbook sequence
translates to the centered-average limit at zero. -/
theorem ae_tendsto_centeredAverage_of_ae_tendsto_average
    (X : ℕ → Ω → ℝ) (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) μ μ)
    (hraw :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop (𝓝 μ[X 1])) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ centeredAverage μ (fun k ↦ X (k + 1)) n ω) atTop (𝓝 0) := by
  filter_upwards [hraw] with ω hω
  have heq :
      (fun n ↦ centeredAverage μ (fun k ↦ X (k + 1)) n ω) =ᶠ[atTop]
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n - μ[X 1]) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact centeredAverage_shift_eq_average_sub_mean μ X hX_ident ω (Nat.succ_le_iff.mp hn)
  have hcentered :
      Tendsto (fun n ↦ centeredAverage μ (fun k ↦ X (k + 1)) n ω) atTop
        (𝓝 (μ[X 1] - μ[X 1])) := by
    refine Tendsto.congr' heq.symm ?_
    exact hω.sub tendsto_const_nhds
  simpa using hcentered

/-- On a probability space, let `X 1, X 2, …` be a pairwise independent sequence of real random
variables, each with the distribution of `X 1`. If `X 1` is square integrable, every term is
integrable and the centered empirical averages converge almost surely to zero. -/
theorem strongLaw_of_pairwiseIndep_identDistrib_memLp_two
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX1_memLp : MemLp (X 1) 2 P)
    (hX_indep : Pairwise fun i j ↦ X (i + 1) ⟂ᵢ[P] X (j + 1))
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) :
    SatisfiesStrongLaw P (fun n ↦ X (n + 1)) := by
  refine ⟨?_, ?_⟩
  · -- Each shifted term is integrable because every square-integrable random variable is.
    intro n
    exact ((hX_ident n).memLp_iff.mpr hX1_memLp).integrable (by norm_num)
  · -- Apply the pairwise-independent strong law to the shifted sequence and center the limit.
    have hraw :
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop
          (𝓝 P[X 1]) := by
      simpa using
        ProbabilityTheory.strong_law_ae_real (fun n ↦ X (n + 1))
          (hX1_memLp.integrable (by norm_num)) hX_indep hX_ident
    exact ProbabilityTheory.ae_tendsto_centeredAverage_of_ae_tendsto_average P X hX_ident hraw

/-- For the textbook sequence `X₁, X₂, …`, represented by `X 1, X 2, …`, the weak law amounts to
integrability of all terms together with convergence in probability of the centered empirical
averages to `0`. -/
theorem satisfiesWeakLaw_shift_iff (X : ℕ → Ω → ℝ) :
    SatisfiesWeakLaw μ (fun n ↦ X (n + 1)) ↔
      (∀ n, Integrable (X (n + 1)) μ) ∧
        TendstoInMeasure μ
          (fun n ω ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n)
          atTop 0 := by
  -- Proof comment: the only nontrivial step is transporting convergence in measure
  -- across the pointwise equality from `centeredAverage_shift_eq_sum_Icc_div`.
  have havg :
      centeredAverage μ (fun n ↦ X (n + 1)) =
        fun n ω ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n := by
    funext n
    exact centeredAverage_shift_eq_sum_Icc_div μ X n
  constructor
  · rintro ⟨hInt, hT⟩
    refine ⟨?_, ?_⟩
    · simpa using hInt
    · simpa [havg] using hT
  · rintro ⟨hInt, hT⟩
    refine ⟨?_, ?_⟩
    · simpa using hInt
    · simpa [havg] using hT

/-- For the textbook sequence `X₁, X₂, …`, represented by `X 1, X 2, …`, the weak law is
equivalently expressed by the vanishing of the deviation probabilities of the centered empirical
averages. This is the textbook expansion of
`satisfiesWeakLaw_shift_iff` via `tendstoInMeasure_iff_norm`. -/
theorem satisfiesWeakLaw_shift_iff_measure (X : ℕ → Ω → ℝ) :
    SatisfiesWeakLaw μ (fun n ↦ X (n + 1)) ↔
      (∀ n, Integrable (X (n + 1)) μ) ∧
        ∀ ⦃ε : ℝ⦄, 0 < ε →
          Tendsto
            (fun n ↦ μ {ω | ε ≤ |(∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n|})
            atTop (𝓝 0) := by
  rw [satisfiesWeakLaw_shift_iff]
  constructor
  · rintro ⟨hInt, hT⟩
    refine ⟨hInt, ?_⟩
    intro ε hε
    -- Proof comment: rewrite convergence in measure with the norm criterion and
    -- simplify `‖x - 0‖` to `|x|` on `ℝ`.
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using
      (MeasureTheory.tendstoInMeasure_iff_norm
        (μ := μ)
        (l := atTop)
        (f := fun n ω ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n)
        (g := 0)).mp hT ε hε
  · rintro ⟨hInt, hT⟩
    refine ⟨hInt, ?_⟩
    rw [MeasureTheory.tendstoInMeasure_iff_norm]
    intro ε hε
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using hT (ε := ε) hε

/-- For the textbook sequence `X₁, X₂, …`, represented by `X 1, X 2, …`, the strong law amounts to
integrability of all terms together with almost sure convergence of the centered empirical
averages to `0`. -/
theorem satisfiesStrongLaw_shift_iff (X : ℕ → Ω → ℝ) :
    SatisfiesStrongLaw μ (fun n ↦ X (n + 1)) ↔
      (∀ n, Integrable (X (n + 1)) μ) ∧
        ∀ᵐ ω ∂μ, Tendsto
          (fun n ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n) atTop (𝓝 0) := by
  -- Proof comment: rewrite the almost-sure convergence statement pointwise using
  -- the same average identity as in the weak-law formulation.
  have havg :
      ∀ ω,
        (fun n ↦ centeredAverage μ (fun k ↦ X (k + 1)) n ω) =
          fun n ↦ (∑ i ∈ Finset.Icc 1 n, (X i ω - μ[X i])) / n := by
    intro ω
    funext n
    simpa using congrFun (centeredAverage_shift_eq_sum_Icc_div μ X n) ω
  constructor
  · rintro ⟨hInt, hT⟩
    refine ⟨?_, ?_⟩
    · simpa using hInt
    · filter_upwards [hT] with ω hω
      simpa [havg ω] using hω
  · rintro ⟨hInt, hT⟩
    refine ⟨?_, ?_⟩
    · simpa using hInt
    · filter_upwards [hT] with ω hω
      simpa [havg ω] using hω

/-- The series with terms `(Real.log (n + 1))^2 / (n + 1)^2` is summable. -/
private lemma summable_logSq_inv_sq_natSucc :
    Summable (fun n : ℕ ↦ ((Real.log (n + 1)) ^ 2) * (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹)) := by
  let f : ℕ → ℝ := fun n ↦ ((Real.log (n + 1)) ^ 2) * (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹)
  let g : ℕ → ℝ := fun n ↦ (((n + 1 : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  have hLittleReal :
      (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop] fun x ↦ x ^ ((2 : ℝ)⁻¹) := by
    -- Proof comment: logarithmic powers are dominated by any positive power at infinity.
    simpa using
      (isLittleO_log_rpow_rpow_atTop (r := (2 : ℝ)) (s := (2 : ℝ)⁻¹) (by positivity))
  have hShiftTendsto : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    -- Proof comment: the shifted natural cast still tends to `∞`.
    simpa using ((tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop)
  have hLittleNat :
      (fun n : ℕ ↦ (Real.log (n + 1 : ℝ)) ^ (2 : ℝ)) =o[atTop] fun n ↦
        (n + 1 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    -- Proof comment: compose the real asymptotic directly with the shifted natural cast.
    simpa [Function.comp_def] using hLittleReal.comp_tendsto hShiftTendsto
  have hEventually :
      ∀ᶠ n : ℕ in atTop, (Real.log (n + 1 : ℝ)) ^ (2 : ℝ) ≤ (n + 1 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    filter_upwards [hLittleNat.eventuallyLE] with n hn
    have hlogBaseNonneg : 0 ≤ Real.log (n + 1 : ℝ) := by
      refine Real.log_nonneg ?_
      norm_num
    have hlogNonneg : 0 ≤ (Real.log (n + 1 : ℝ)) ^ (2 : ℝ) := by
      exact Real.rpow_nonneg hlogBaseNonneg _
    have hpowNonneg : 0 ≤ (n + 1 : ℝ) ^ ((2 : ℝ)⁻¹) := by
      exact Real.rpow_nonneg (by positivity) _
    simpa [Real.norm_eq_abs,
      abs_of_nonneg hlogNonneg, abs_of_nonneg hpowNonneg] using hn
  have hg : Summable g := by
    -- Proof comment: the comparison target is a shifted `p`-series with exponent `3 / 2`.
    simpa [g] using
      ((summable_nat_add_iff 1).2
        ((Real.summable_nat_rpow_inv).2 (by norm_num : 1 < (3 / 2 : ℝ))))
  refine Summable.of_norm_bounded_eventually_nat (g := g) hg ?_
  filter_upwards [hEventually] with n hn
  have hlog :
      (Real.log (n + 1 : ℝ)) ^ 2 ≤ (n + 1 : ℝ) ^ ((2 : ℝ)⁻¹) := by
    simpa [Real.rpow_natCast] using hn
  have hsqInvNonneg : 0 ≤ (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
    positivity
  have hf_nonneg : 0 ≤ f n := by
    dsimp [f]
    exact mul_nonneg (sq_nonneg _) hsqInvNonneg
  calc
    ‖f n‖ = f n := by
      exact abs_of_nonneg hf_nonneg
    _ ≤ (n + 1 : ℝ) ^ ((2 : ℝ)⁻¹) * (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
      dsimp [f]
      exact mul_le_mul_of_nonneg_right hlog hsqInvNonneg
    _ = g n := by
      dsimp [g]
      have hpos : 0 < (n + 1 : ℝ) := by
        positivity
      have hnonneg : 0 ≤ (n + 1 : ℝ) := hpos.le
      have hpowInv : (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) = (n + 1 : ℝ) ^ (-(2 : ℝ)) := by
        calc
          (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) = (((n + 1 : ℝ) ^ (2 : ℝ))⁻¹) := by
            simp
          _ = (n + 1 : ℝ) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_neg hnonneg]
      rw [hpowInv, ← Real.rpow_neg hnonneg, ← Real.rpow_add hpos]
      norm_num

/-- On a probability space, the real-valued sequence `X 1, X 2, …` satisfies the strong law of
large numbers if its terms are pairwise independent, square integrable, and have uniformly
bounded variances. Its empirical averages centered by the individual expectations converge
almost surely to zero. -/
theorem strong_law_of_pairwise_indep_bdd_variance
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (hX_pairwise_indep : Pairwise fun i j ↦ X (i + 1) ⟂ᵢ[P] X (j + 1))
    (hX_var_bdd : BddAbove (Set.range fun n : ℕ ↦ Var[X (n + 1); P])) :
    SatisfiesStrongLaw P (fun n ↦ X (n + 1)) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X (n + 1) ω - P[X (n + 1)]
  have hY_memLp : ∀ n, MemLp (Y n) 2 P := by
    intro n
    exact (hX_memLp n).sub (memLp_const _)
  have hY_centered : ∀ n, P[Y n] = 0 := by
    intro n
    rw [show Y n = fun ω ↦ X (n + 1) ω - P[X (n + 1)] by rfl]
    rw [integral_sub ((hX_memLp n).integrable (by simp)) (integrable_const _)]
    simp
  have hY_uncorrelated : Pairwise fun i j ↦ cov[Y i, Y j; P] = 0 := by
    intro i j hij
    have hXi_int : Integrable (X (i + 1)) P := (hX_memLp i).integrable (by simp)
    have hXj_int : Integrable (X (j + 1)) P := (hX_memLp j).integrable (by simp)
    have hcov :
        cov[X (i + 1), X (j + 1); P] = 0 :=
      (hX_pairwise_indep hij).covariance_eq_zero (hX_memLp i) (hX_memLp j)
    simpa [Y, hXi_int, hXj_int] using hcov
  have hY_var :
      ∀ n, Var[Y n; P] = Var[X (n + 1); P] := by
    intro n
    simp [Y, variance_sub_const (hX_memLp n).aestronglyMeasurable]
  let a : ℕ → NNReal := fun n ↦ n + 1
  -- Apply `ProbabilityTheory.ae_tendsto_abs_partialSum_div` to the centered sequence `Y`
  -- with weights `a n = n + 1`. The uniform variance bound controls the log-square weighted
  -- series.
  refine ⟨fun n ↦ (hX_memLp n).integrable (by simp), ?_⟩
  have ha_mono : Monotone a := by
    -- Proof comment: the normalization `a n = n + 1` is the canonical increasing choice.
    intro m n hmn
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  have ha_tendsto : Tendsto a atTop atTop := by
    -- Proof comment: the shifted natural sequence still tends to `∞`, and coercion to `NNReal`
    -- preserves that fact.
    rw [← NNReal.tendsto_coe_atTop]
    simpa [a] using ((tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop)
  have hseriesScalar :
      Summable (fun n : ℕ ↦ ((Real.log (n + 1)) ^ 2) * (((n + 1 : ℝ) ^ (2 : ℕ))⁻¹)) :=
    summable_logSq_inv_sq_natSucc
  let V : ℝ := sSup (Set.range fun n : ℕ ↦ Var[X (n + 1); P])
  have hseriesBound :
      Summable (fun n : ℕ ↦ V * (((Real.log (n + 1)) ^ 2) * (((a n : ℝ) ^ (2 : ℕ))⁻¹))) := by
    -- Proof comment: multiply the scalar summable series by the uniform variance bound `V`.
    simpa [a, mul_assoc, mul_left_comm, mul_comm] using hseriesScalar.mul_left V
  have hseries :
      Summable (fun n : ℕ ↦
        ((Real.log (n + 1)) ^ 2) * (((a n : ℝ) ^ (2 : ℕ))⁻¹) * Var[Y n; P]) := by
    -- Proof comment: compare the theorem's weighted variance series with the scalar series scaled
    -- by the supremum bound on `Var[X (n + 1); P]`.
    refine Summable.of_nonneg_of_le ?_ ?_ hseriesBound
    · intro n
      have hbaseNonneg : 0 ≤ ((Real.log (n + 1)) ^ 2) * (((a n : ℝ) ^ (2 : ℕ))⁻¹) := by
        positivity
      exact mul_nonneg hbaseNonneg (variance_nonneg _ _)
    · intro n
      have hvarLe : Var[X (n + 1); P] ≤ V := by
        dsimp [V]
        exact le_csSup hX_var_bdd (Set.mem_range_self n)
      have hbaseNonneg : 0 ≤ ((Real.log (n + 1)) ^ 2) * (((a n : ℝ) ^ (2 : ℕ))⁻¹) := by
        positivity
      rw [hY_var n]
      simpa [a, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hvarLe hbaseNonneg)
  filter_upwards
    [ae_tendsto_abs_partialSum_div P Y a ha_mono ha_tendsto
      hY_memLp hY_centered hY_uncorrelated hseries] with ω hω
  -- The denominator at step `n + 1` is exactly the weight `a n`.
  have hnorm :
      (fun n ↦ ‖centeredAverage P (fun k ↦ X (k + 1)) (n + 1) ω‖) =
        (fun n ↦ abs (partialSum Y (n + 1) ω) / (a n : ℝ)) := by
    funext n
    simp [centeredAverage, centeredPartialSum, Y, a, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]
  apply (tendsto_add_atTop_iff_nat 1).1
  apply tendsto_zero_iff_norm_tendsto_zero.2
  rwa [hnorm]

/-- The `n`th strong-law truncation, obtained from `X_{n+1}` by cutting it off
outside the event `|X_{n+1}| ≤ n + 1`. -/
def strongLawTruncation (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  Set.indicator {ω | |X (n + 1) ω| ≤ (n + 1 : ℝ)} (X (n + 1))

omit [MeasurableSpace Ω] in
/-- The strong-law truncation is exactly `X_{n+1}` on the event `|X_{n+1}| ≤ n + 1` and `0`
outside it. -/
@[simp]
theorem strongLawTruncation_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strongLawTruncation X n ω = if |X (n + 1) ω| ≤ (n + 1 : ℝ) then X (n + 1) ω else 0 := by
  simp [strongLawTruncation, Set.indicator_apply]

omit [MeasurableSpace Ω] in
/-- The absolute value of the strong-law truncation is the nonnegative truncation of
`|X (n + 1)|` at `n + 1`. -/
private theorem abs_strongLawTruncation_eq_truncation_abs
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    |strongLawTruncation X n ω| =
      truncation (fun ω ↦ |X (n + 1) ω|) (n + 1 : ℝ) ω := by
  -- Proof comment: rewrite the nonnegative truncation as an indicator on `(0, n + 1]` and compare
  -- it pointwise with the absolute value of the textbook truncation.
  rw [truncation_eq_of_nonneg fun x ↦ abs_nonneg (X (n + 1) x)]
  by_cases h : |X (n + 1) ω| ≤ (n + 1 : ℝ)
  · by_cases hzero : X (n + 1) ω = 0
    · simp [strongLawTruncation_apply, Function.comp, Set.indicator, hzero]
    · have hmem : |X (n + 1) ω| ∈ Set.Ioc (0 : ℝ) (n + 1 : ℝ) := by
        refine ⟨abs_pos.mpr hzero, h⟩
      simp [strongLawTruncation_apply, Function.comp, Set.indicator, h, hmem]
  · have hnotmem : |X (n + 1) ω| ∉ Set.Ioc (0 : ℝ) (n + 1 : ℝ) := by
      simp [Set.mem_Ioc, h, not_false_eq_true]
    simp [strongLawTruncation_apply, Function.comp, Set.indicator, h, hnotmem]

/-- If the positive-index terms have the law of `X 1` under `P`, the second moment of the
`n`th strong-law truncation equals the second moment of `|X 1|` truncated at `n + 1`. -/
private theorem strongLawTruncation_secondMoment_eq
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (n : ℕ) :
    P[fun ω ↦ strongLawTruncation X n ω ^ 2] =
      P[fun ω ↦ truncation (fun ω ↦ |X 1 ω|) (n + 1 : ℝ) ω ^ 2] := by
  have h_ident_trunc_sq :
      IdentDistrib
        (fun ω ↦ truncation (fun ω ↦ |X (n + 1) ω|) (n + 1 : ℝ) ω ^ 2)
        (fun ω ↦ truncation (fun ω ↦ |X 1 ω|) (n + 1 : ℝ) ω ^ 2)
        P P := by
    -- Proof comment: identical distribution is preserved by absolute value, truncation, and
    -- squaring, so the two truncated second moments have the same integral.
    simpa only [Function.comp_apply, Real.norm_eq_abs] using
      ((hX_ident n).norm.truncation (A := (n + 1 : ℝ))).sq
  calc
    P[fun ω ↦ strongLawTruncation X n ω ^ 2]
        = P[fun ω ↦ |strongLawTruncation X n ω| ^ 2] := by
            -- Proof comment: replace the square by the square of the absolute value.
            congr 1
            ext ω
            exact (sq_abs (strongLawTruncation X n ω)).symm
    _ = P[fun ω ↦ truncation (fun ω ↦ |X (n + 1) ω|) (n + 1 : ℝ) ω ^ 2] := by
            -- Proof comment: the previous helper identifies the absolute truncation pointwise.
            congr 1
            ext ω
            exact congrArg (fun t : ℝ ↦ t ^ 2)
              (abs_strongLawTruncation_eq_truncation_abs X n ω)
    _ = P[fun ω ↦ truncation (fun ω ↦ |X 1 ω|) (n + 1 : ℝ) ω ^ 2] := by
            exact h_ident_trunc_sq.integral_eq

/-- If the positive-index terms have the law of the integrable `X 1` under `P`, each finite
sum of truncated second moments weighted by `(n + 1)⁻²` is bounded by `2 * P[|X 1|]`. -/
private theorem sum_truncation_secondMoment_le_two_mul_mean_abs
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_integrable : Integrable (X 1) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (K : ℕ) :
    ∑ n ∈ Finset.range K, P[fun ω ↦ strongLawTruncation X n ω ^ 2] / ((n + 1 : ℝ) ^ 2)
      ≤ 2 * P[fun ω ↦ |X 1 ω|] := by
  let Z := fun ω ↦ |X 1 ω|
  have hZ : Integrable Z P := by
    simpa only [Z, Real.norm_eq_abs] using hX_integrable.norm
  have hsum := @sum_variance_truncation_le Ω ⟨P⟩ ‹IsProbabilityMeasure P›
    Z hZ (fun ω ↦ abs_nonneg (X 1 ω)) (K + 1)
  calc
    ∑ n ∈ Finset.range K, P[fun ω ↦ strongLawTruncation X n ω ^ 2] / ((n + 1 : ℝ) ^ 2)
      = ∑ n ∈ Finset.range K,
          (((n + 1 : ℝ) ^ 2)⁻¹ *
            P[fun ω ↦ truncation Z (n + 1 : ℝ) ω ^ 2]) := by
            -- Proof comment: rewrite each term using the law-invariant truncation moment identity.
            refine Finset.sum_congr rfl ?_
            intro n hn
            rw [strongLawTruncation_secondMoment_eq P X
              hX_ident]
            rw [div_eq_mul_inv, mul_comm]
    _ = ∑ j ∈ Finset.range (K + 1),
          (((j : ℝ) ^ 2)⁻¹ * P[fun ω ↦ truncation Z j ω ^ 2]) := by
          -- Proof comment: add the harmless `j = 0` term to match mathlib's truncation estimate.
          symm
          rw [Finset.sum_range_succ']
          simp [truncation_zero, Z]
    _ ≤ 2 * P[fun ω ↦ |X 1 ω|] := by
          simpa [Z] using hsum

/-- Suppose the positive-index terms of a real sequence have the law of the integrable
variable `X 1` under the probability measure `P`. The series of second moments of the truncations
`Yₙ = Xₙ 1_{|Xₙ| ≤ n}`, weighted by `n⁻²` for `n ≥ 1`, is bounded by `4 * P[|X 1|]`. -/
theorem tsum_strongLawTruncation_sq_le_four_mul_mean_abs
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_integrable : Integrable (X 1) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) :
    (∑' n : ℕ, P[fun ω ↦ strongLawTruncation X n ω ^ 2] / ((n + 1 : ℝ) ^ 2)) ≤
      4 * P[fun ω ↦ |X 1 ω|] := by
  have hnonneg_term :
      ∀ n : ℕ, 0 ≤ P[fun ω ↦ strongLawTruncation X n ω ^ 2] / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hnum : 0 ≤ P[fun ω ↦ strongLawTruncation X n ω ^ 2] := by
      exact integral_nonneg fun ω ↦ sq_nonneg (strongLawTruncation X n ω)
    exact div_nonneg hnum (sq_nonneg ((n + 1 : ℝ)))
  have hpartial :
      ∀ K : ℕ,
        ∑ n ∈ Finset.range K, P[fun ω ↦ strongLawTruncation X n ω ^ 2] / ((n + 1 : ℝ) ^ 2) ≤
          4 * P[fun ω ↦ |X 1 ω|] := by
    intro K
    have htwo := sum_truncation_secondMoment_le_two_mul_mean_abs
      P X hX_integrable hX_ident K
    have habs_nonneg : 0 ≤ P[fun ω ↦ |X 1 ω|] := by
      exact integral_nonneg fun ω ↦ abs_nonneg (X 1 ω)
    linarith
  -- Proof comment: the finite partial sums are nonnegative and uniformly bounded, so the series
  -- is bounded by the same constant; the stronger intermediate factor `2` implies the stated `4`.
  exact Real.tsum_le_of_sum_range_le hnonneg_term hpartial

/-- The partial sum of the strong-law truncations `Y₁, …, Yₙ`. -/
def strongLawTruncationPartialSum (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  _root_.partialSum (strongLawTruncation X) n

-- Proof sketch: use the first Borel--Cantelli lemma for the events
-- `{ω | |X (n + 1) ω| > n + 1}` together with identical distribution and integrability of `X 1`
-- to show that the original and truncated sequences differ only finitely often almost surely;
-- then the normalized difference of the corresponding partial sums tends to `0`, so the almost
-- sure limit of the truncated averages is also the almost sure limit of the original averages.

omit [MeasurableSpace Ω] in
/-- The truncation differs from the original summand exactly on the event
`|X (n + 1)| > n + 1`. -/
private theorem strongLawTruncation_ne_iff
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    strongLawTruncation X n ω ≠ X (n + 1) ω ↔ (n + 1 : ℝ) < |X (n + 1) ω| := by
  by_cases h : |X (n + 1) ω| ≤ (n + 1 : ℝ)
  · -- Proof comment: on the truncation event, the indicator keeps the original value.
    simp [strongLawTruncation_apply, h, not_lt_of_ge h]
  · -- Proof comment: off the truncation event, the indicator is zero, and positivity of `n + 1`
    -- forces the original value to be nonzero.
    have hlt : (n + 1 : ℝ) < |X (n + 1) ω| := lt_of_not_ge h
    have hx : X (n + 1) ω ≠ 0 := by
      exact abs_pos.mp (lt_trans (by positivity) hlt)
    simpa [strongLawTruncation_apply, h, hlt, eq_comm] using hx

/-- The mismatch probabilities between the original and truncated summands
form a summable series. -/
private theorem strongLawTruncation_mismatch_prob_summable
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_integrable : Integrable (X 1) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) :
    (∑' n : ℕ, P ({ω | strongLawTruncation X n ω ≠ X (n + 1) ω})) < ⊤ := by
  have htop :
      (∑' n : ℕ, P ({ω | |X 1 ω| ∈ Set.Ioi (n : ℝ)})) < ⊤ := by
    have hY : Integrable (fun ω ↦ |X 1 ω|) P := by
      simpa only [Real.norm_eq_abs] using hX_integrable.norm
    exact @ProbabilityTheory.tsum_prob_mem_Ioi_lt_top Ω
      ⟨P⟩ ‹IsProbabilityMeasure P›
      (fun ω ↦ |X 1 ω|) hY (fun ω ↦ abs_nonneg _)
  have hle :
      (∑' n : ℕ, P ({ω | strongLawTruncation X n ω ≠ X (n + 1) ω})) ≤
        ∑' n : ℕ, P ({ω | |X 1 ω| ∈ Set.Ioi (n : ℝ)}) := by
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    calc
      P ({ω | strongLawTruncation X n ω ≠ X (n + 1) ω})
          = P ({ω | |X (n + 1) ω| ∈ Set.Ioi ((n + 1 : ℝ))}) := by
            congr 1
            ext ω
            simpa [Set.mem_Ioi] using (strongLawTruncation_ne_iff X n ω)
      _ = P ({ω | |X 1 ω| ∈ Set.Ioi ((n + 1 : ℝ))}) := by
            exact (hX_ident n).norm.measure_mem_eq measurableSet_Ioi
      _ ≤ P ({ω | |X 1 ω| ∈ Set.Ioi (n : ℝ)}) := by
            refine measure_mono fun ω hω ↦ ?_
            have hω' : (n + 1 : ℝ) < |X 1 ω| := by
              simpa [Set.mem_Ioi] using hω
            simpa [Set.mem_Ioi] using lt_trans (by exact_mod_cast Nat.lt_succ_self n) hω'
  exact lt_of_le_of_lt hle htop

omit [MeasurableSpace Ω] in
/-- Once the truncation agrees with the original sequence on the tail, the
difference of the corresponding partial sums is constant. -/
private theorem strongLawTruncation_gap_eq_of_tail_eq
    (X : ℕ → Ω → ℝ) (ω : Ω) {N n : ℕ}
    (hn : N ≤ n)
    (h_tail : ∀ m ≥ N, strongLawTruncation X m ω = X (m + 1) ω) :
    strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω =
      strongLawTruncationPartialSum X N ω - ∑ i ∈ Finset.range N, X (i + 1) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hsum :
      ∑ j ∈ Finset.range k, strongLawTruncation X (N + j) ω =
        ∑ j ∈ Finset.range k, X (N + j + 1) ω := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact h_tail (N + j) (Nat.le_add_right N j)
  -- Proof comment: split both partial sums at the last mismatch index `N` and cancel the common
  -- tail, which agrees termwise by hypothesis.
  simp only [strongLawTruncationPartialSum, partialSum_apply]
  rw [Finset.sum_range_add, Finset.sum_range_add]
  rw [hsum]
  abel

omit [MeasurableSpace Ω] in
/-- After the last mismatch, the truncation gap is eventually constant. -/
private theorem strongLawTruncation_gap_eventually_constant
    (X : ℕ → Ω → ℝ) (ω : Ω) (N : ℕ)
    (h_tail : ∀ m ≥ N, strongLawTruncation X m ω = X (m + 1) ω) :
    ∀ᶠ n in atTop,
      strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω =
        strongLawTruncationPartialSum X N ω - ∑ i ∈ Finset.range N, X (i + 1) ω := by
  -- Proof comment: every sufficiently large partial sum has the same tail, so the gap stabilizes.
  filter_upwards [eventually_ge_atTop N] with n hn
  exact strongLawTruncation_gap_eq_of_tail_eq X ω hn h_tail

/-- The normalized gap between the truncated and original partial sums tends
to `0` almost surely. -/
private theorem ae_tendsto_strongLawTruncation_gap_zero
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_integrable : Integrable (X 1) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          (strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω) / n)
        atTop (𝓝 0) := by
  have hsummable :
      (∑' n : ℕ, P ({ω | strongLawTruncation X n ω ≠ X (n + 1) ω})) < ⊤ :=
    strongLawTruncation_mismatch_prob_summable P X hX_integrable hX_ident
  filter_upwards [MeasureTheory.ae_eventually_notMem hsummable.ne] with ω hω
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
  have htail : ∀ m ≥ N, strongLawTruncation X m ω = X (m + 1) ω := by
    intro m hm
    exact not_not.mp (hN m hm)
  have hconst :
      (fun n : ℕ ↦
        (strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω) / n) =ᶠ[atTop]
        (fun n : ℕ ↦
          (strongLawTruncationPartialSum X N ω - ∑ i ∈ Finset.range N, X (i + 1) ω) / n) := by
    filter_upwards [strongLawTruncation_gap_eventually_constant X ω N htail] with n hn
    exact congrArg (fun x : ℝ ↦ x / n) hn
  -- Proof comment: the numerator is eventually constant, so dividing by `n` forces convergence to
  -- `0`.
  refine Tendsto.congr' hconst.symm ?_
  exact tendsto_const_div_atTop_nhds_zero_nat
    (strongLawTruncationPartialSum X N ω - ∑ i ∈ Finset.range N, X (i + 1) ω)

/-- Suppose the positive-index terms `X (n + 1)` have the same distribution as the integrable
variable `X 1` under the probability measure `P`. If the truncated averages `Tₙ / n` converge
almost surely to `P[X 1]`, then the shifted sequence satisfies the strong law of large numbers. -/
theorem strongLaw_of_truncation
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_integrable : Integrable (X 1) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (h_trunc :
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ strongLawTruncationPartialSum X n ω / n) atTop (𝓝 P[X 1])) :
    SatisfiesStrongLaw P (fun n ↦ X (n + 1)) := by
  refine ⟨?_, ?_⟩
  · -- Proof comment: each shifted summand is integrable because it has the same distribution as
    -- the integrable random variable `X 1`.
    intro n
    exact (hX_ident n).symm.integrable_snd hX_integrable
  · -- Proof comment: Borel-Cantelli shows that the truncation gap is negligible after division by
    -- `n`, so the raw averages have the same almost sure limit as the truncated averages.
    have hgap :
        ∀ᵐ ω ∂P,
          Tendsto
            (fun n : ℕ ↦
              (strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω) / n)
            atTop (𝓝 0) :=
      ae_tendsto_strongLawTruncation_gap_zero P X hX_integrable hX_ident
    have hraw :
        ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop
          (𝓝 P[X 1]) := by
      filter_upwards [h_trunc, hgap] with ω hω_trunc hω_gap
      have hsub :
          Tendsto
            (fun n : ℕ ↦
              strongLawTruncationPartialSum X n ω / n -
                (strongLawTruncationPartialSum X n ω -
                  ∑ i ∈ Finset.range n, X (i + 1) ω) / n)
            atTop (𝓝 (P[X 1] - 0)) := by
        exact hω_trunc.sub hω_gap
      have hrawω :
          Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X (i + 1) ω) / n) atTop
            (𝓝 (P[X 1] - 0)) := by
        refine Tendsto.congr' ?_ hsub
        refine Filter.Eventually.of_forall fun n ↦ ?_
        change
          strongLawTruncationPartialSum X n ω / n -
              (strongLawTruncationPartialSum X n ω - ∑ i ∈ Finset.range n, X (i + 1) ω) / n =
            (∑ i ∈ Finset.range n, X (i + 1) ω) / n
        rw [← sub_div, sub_sub_cancel]
      simpa using hrawω
    exact ae_tendsto_centeredAverage_of_ae_tendsto_average P X hX_ident hraw

private lemma weighted_sum_eq
    (z : ℕ → ℝ) :
    ∀ n,
      ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * z i) =
        (n : ℝ) * ∑ i ∈ Finset.range n, z i -
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, weighted_sum_eq z n,
        Nat.cast_add, Nat.cast_one]
      ring

private lemma weighted_sum_div_eq_sub_cesaro
    (z : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * z i) =
      ∑ i ∈ Finset.range n, z i -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j := by
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hn
  rw [weighted_sum_eq]
  calc
    (n : ℝ)⁻¹ *
        ((n : ℝ) * ∑ i ∈ Finset.range n, z i -
          ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j) =
      (n : ℝ)⁻¹ * ((n : ℝ) * ∑ i ∈ Finset.range n, z i) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j := by
          ring
    _ = ∑ i ∈ Finset.range n, z i -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j := by
          rw [← mul_assoc, inv_mul_cancel₀ hnR, one_mul]

private lemma weighted_sum_div_eq_partialSum_sub_cesaro
    {Ω : Type u} (Z : ℕ → Ω → ℝ) (ω : Ω) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * Z i ω) =
      partialSum Z n ω - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω := by
  let z : ℕ → ℝ := fun i ↦ Z i ω
  calc
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * Z i ω)
        = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * z i) := by
            simp [z]
    _ = ∑ i ∈ Finset.range n, z i -
          (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, z j := by
            exact weighted_sum_div_eq_sub_cesaro z hn
    _ = partialSum Z n ω - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω := by
            simp [partialSum_apply, z]

/-- On a probability space, suppose the positive-index terms `X (n + 1)` are jointly independent
and square integrable, and the series of their variances divided by the squares of their indices
is summable. These terms are integrable and their empirical averages, centered by the individual
expectations, converge almost surely to zero. -/
theorem strongLaw_of_summableVariance
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_memLp : ∀ n, MemLp (X (n + 1)) 2 P)
    (hX_var_summable : Summable (fun n : ℕ ↦ Var[X (n + 1); P] / (n + 1 : ℝ) ^ 2)) :
    SatisfiesStrongLaw P (fun n ↦ X (n + 1)) := by
  let Z : ℕ → Ω → ℝ :=
    fun n ω ↦ ((n + 1 : ℝ)⁻¹) * (X (n + 1) ω - P[X (n + 1)])
  have hZ_indep : iIndepFun Z P := by
    let g : ℕ → ℝ → ℝ :=
      fun n x ↦ ((n + 1 : ℝ)⁻¹) * (x - P[X (n + 1)])
    have hZ : Z = (fun n ↦ g n ∘ X (n + 1)) := by
      funext n ω
      rfl
    rw [hZ]
    exact hX_indep.comp g (fun _ ↦ by fun_prop)
  have hZ_memLp : ∀ n, MemLp (Z n) 2 P := by
    intro n
    simpa [Z] using ((hX_memLp n).sub (memLp_const _)).const_mul ((n + 1 : ℝ)⁻¹)
  have hZ_centered : ∀ n, P[Z n] = 0 := by
    intro n
    change P[fun ω ↦ ((n + 1 : ℝ)⁻¹) * (X (n + 1) ω - P[X (n + 1)])] = 0
    rw [integral_const_mul,
      integral_sub ((hX_memLp n).integrable (by norm_num)) (integrable_const _), integral_const]
    simp
  have hZ_var : ∀ n, Var[Z n; P] = Var[X (n + 1); P] / (n + 1 : ℝ) ^ 2 := by
    intro n
    change Var[fun ω ↦ ((n + 1 : ℝ)⁻¹) * (X (n + 1) ω - P[X (n + 1)]); P] = _
    rw [variance_const_mul]
    simp [variance_sub_const (hX_memLp n).aestronglyMeasurable, div_eq_mul_inv, pow_two,
      mul_assoc, mul_comm]
  have hZ_var_summable : Summable (fun n : ℕ ↦ Var[Z n; P]) := by
    simpa [hZ_var] using hX_var_summable
  obtain ⟨Y, _, hY_tendsto⟩ :=
    exists_memLp_two_ae_tendsto_partialSum_of_iIndepFun_summable_variance
      P Z hZ_indep hZ_memLp hZ_centered hZ_var_summable
  refine ⟨fun n ↦ (hX_memLp n).integrable (by norm_num), ?_⟩
  filter_upwards [hY_tendsto] with ω hω
  have hCesaro :
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω)
        atTop (𝓝 (Y ω)) := by
    simpa [smul_eq_mul] using hω.cesaro
  have hBridge :
      Tendsto
        (fun n : ℕ ↦
          partialSum Z n ω - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω)
        atTop (𝓝 0) := by
    simpa using hω.sub hCesaro
  have hEq :
      (fun n ↦ centeredAverage P (fun k ↦ X (k + 1)) n ω) =ᶠ[atTop]
        (fun n : ℕ ↦
          partialSum Z n ω - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := Nat.succ_le_iff.mp hn
    have hcentered :
        ∑ i ∈ Finset.range n, (X (i + 1) ω - P[X (i + 1)]) =
          ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * Z i ω) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiR : (i + 1 : ℝ) ≠ 0 := by positivity
      simp [Z, hiR]
    calc
      centeredAverage P (fun k ↦ X (k + 1)) n ω
          = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((i + 1 : ℝ) * Z i ω) := by
            rw [centeredAverage, centeredPartialSum, partialSum_apply,
              div_eq_mul_inv, mul_comm, hcentered]
      _ = partialSum Z n ω - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partialSum Z i ω := by
            exact weighted_sum_div_eq_partialSum_sub_cesaro Z ω hn'
  exact Tendsto.congr' hEq.symm hBridge

end

end ProbabilityTheory
