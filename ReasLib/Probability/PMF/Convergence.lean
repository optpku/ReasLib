/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.PMF.Real
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of probability mass functions on the natural numbers

Pointwise convergence of the singleton masses to those of a probability law on
`ℕ` implies convergence of the probabilities of every subset. The proof
splits each event at a finite cutoff. The finite sum converges by pointwise
convergence, and normalization controls the remaining tail masses.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 3.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PMF

/-- Pointwise convergence of the real singleton probabilities of `ℕ`-valued laws. -/
@[expose]
def MassConvergesTo (μn : ℕ → PMF ℕ) (μ : PMF ℕ) : Prop :=
  ∀ k : ℕ, Tendsto (fun n ↦ ((μn n) k).toReal) atTop (𝓝 ((μ k).toReal))

/-- Setwise convergence of `ℕ`-valued laws, expressed through the associated probability measures
on the discrete measurable space `ℕ`. -/
@[expose]
def SetwiseConvergesTo (μn : ℕ → PMF ℕ) (μ : PMF ℕ) : Prop :=
  ∀ A : Set ℕ,
    Tendsto (fun n ↦ ((μn n).toMeasure A).toReal) atTop (𝓝 ((μ.toMeasure A).toReal))

/-- The mass above `m` is one minus the sum of the singleton masses from `0` through `m`. -/
private theorem tail_measure_toReal_eq_one_sub_prefix (p : PMF ℕ) (m : ℕ) :
    ((p.toMeasure {k : ℕ | m < k}).toReal) =
      1 - ∑ k ∈ Finset.range (m + 1), (p k).toReal := by
  -- Rewrite the tail as the complement of the finite prefix and apply the probability-mass
  -- normalization on `univ`.
  have htail :
      {k : ℕ | m < k} = (((Finset.range (m + 1)) : Finset ℕ) : Set ℕ)ᶜ := by
    ext k
    simp
  have hcompl :=
    MeasureTheory.measureReal_compl (μ := p.toMeasure)
      (s := (((Finset.range (m + 1)) : Finset ℕ) : Set ℕ))
      ((Finset.range (m + 1)).finite_toSet.measurableSet)
  have hprefix :
      (p.toMeasure (Set.Iio (m + 1) : Set ℕ)).toReal =
        ∑ k ∈ Finset.range (m + 1), (p k).toReal := by
    have hset : (Set.Iio (m + 1) : Set ℕ) = (((Finset.range (m + 1)) : Finset ℕ) : Set ℕ) := by
      ext k
      simp
    rw [hset]
    simpa using toMeasure_toReal_finset p (Finset.range (m + 1))
  simpa [htail, hprefix, MeasureTheory.Measure.real] using hcompl

/-- Intersecting a set with the finite prefix `{0, ..., m}` rewrites its
probability as the filtered prefix sum of the singleton masses. -/
private theorem pmf_measure_toReal_inter_prefix_eq_sum_filter (p : PMF ℕ) (A : Set ℕ) (m : ℕ)
    [DecidablePred fun k => k ∈ A] :
    ((p.toMeasure (A ∩ ((((Finset.range (m + 1)) : Finset ℕ) : Set ℕ)))).toReal) =
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k => k ∈ A), (p k).toReal) := by
  -- Rewrite the prefix intersection as the set of the filtered finite prefix.
  have hset :
      A ∩ ((((Finset.range (m + 1)) : Finset ℕ) : Set ℕ)) =
        ((((Finset.range (m + 1)).filter (fun k => k ∈ A)) : Finset ℕ) : Set ℕ) := by
    ext k
    simp [and_comm]
  rw [hset]
  -- The resulting set is finite, so its mass is the corresponding finite sum.
  simpa using toMeasure_toReal_finset p ((Finset.range (m + 1)).filter (fun k => k ∈ A))

/-- Splitting a set into a finite prefix and a tail bounds the difference of
the corresponding probabilities by the prefix singleton errors and the two tail masses. -/
private theorem setwise_cutoff_measureReal_bound (p q : PMF ℕ) (A : Set ℕ) (m : ℕ) :
    |((p.toMeasure A).toReal - (q.toMeasure A).toReal)| ≤
      (∑ k ∈ Finset.range (m + 1), |(p k).toReal - (q k).toReal|) +
        ((p.toMeasure {k : ℕ | m < k}).toReal + (q.toMeasure {k : ℕ | m < k}).toReal) := by
  classical
  let B : Set ℕ := ((((Finset.range (m + 1)) : Finset ℕ) : Set ℕ))
  have hB_meas : MeasurableSet B := (Finset.range (m + 1)).finite_toSet.measurableSet
  have hp_split :
      (p.toMeasure (A \ B)).toReal + (p.toMeasure (A ∩ B)).toReal = (p.toMeasure A).toReal := by
    -- Decompose `A` into its tail part and its finite prefix part.
    simpa [MeasureTheory.Measure.real_def] using
      (MeasureTheory.measureReal_sdiff_add_inter (μ := p.toMeasure) (s := A) (t := B) hB_meas)
  have hq_split :
      (q.toMeasure (A \ B)).toReal + (q.toMeasure (A ∩ B)).toReal = (q.toMeasure A).toReal := by
    -- Apply the same decomposition to the comparison law.
    simpa [MeasureTheory.Measure.real_def] using
      (MeasureTheory.measureReal_sdiff_add_inter (μ := q.toMeasure) (s := A) (t := B) hB_meas)
  have htail_subset : A \ B ⊆ {k : ℕ | m < k} := by
    intro k hk
    simp [B] at hk ⊢
    exact hk.2
  have hp_tail_le :
      (p.toMeasure (A \ B)).toReal ≤ (p.toMeasure {k : ℕ | m < k}).toReal :=
    MeasureTheory.measureReal_mono (μ := p.toMeasure) htail_subset
  have hq_tail_le :
      (q.toMeasure (A \ B)).toReal ≤ (q.toMeasure {k : ℕ | m < k}).toReal :=
    MeasureTheory.measureReal_mono (μ := q.toMeasure) htail_subset
  have htail_abs :
      |(p.toMeasure (A \ B)).toReal - (q.toMeasure (A \ B)).toReal| ≤
        (p.toMeasure {k : ℕ | m < k}).toReal + (q.toMeasure {k : ℕ | m < k}).toReal := by
    -- The tail difference is bounded by the sum of the two tail masses.
    have hp_nonneg : 0 ≤ (p.toMeasure (A \ B)).toReal := ENNReal.toReal_nonneg
    have hq_nonneg : 0 ≤ (q.toMeasure (A \ B)).toReal := ENNReal.toReal_nonneg
    have habs :
        |(p.toMeasure (A \ B)).toReal - (q.toMeasure (A \ B)).toReal| ≤
          (p.toMeasure (A \ B)).toReal + (q.toMeasure (A \ B)).toReal := by
      simpa [abs_of_nonneg hp_nonneg, abs_of_nonneg hq_nonneg] using
        (abs_sub_le ((p.toMeasure (A \ B)).toReal) 0 ((q.toMeasure (A \ B)).toReal))
    exact le_trans habs (add_le_add hp_tail_le hq_tail_le)
  have hprefix_abs :
      |(p.toMeasure (A ∩ B)).toReal - (q.toMeasure (A ∩ B)).toReal| ≤
        ∑ k ∈ Finset.range (m + 1), |(p k).toReal - (q k).toReal| := by
    -- Rewrite the prefix masses as finite filtered sums and bound by the full prefix error sum.
    rw [pmf_measure_toReal_inter_prefix_eq_sum_filter, pmf_measure_toReal_inter_prefix_eq_sum_filter]
    let s := (Finset.range (m + 1)).filter (fun k => k ∈ A)
    have hsum :
        |∑ k ∈ s, ((p k).toReal - (q k).toReal)| ≤
          ∑ k ∈ s, |(p k).toReal - (q k).toReal| := by
      simpa using Finset.abs_sum_le_sum_abs (fun k ↦ (p k).toReal - (q k).toReal) s
    have hfilter_le :
        ∑ k ∈ s, |(p k).toReal - (q k).toReal| ≤
          ∑ k ∈ Finset.range (m + 1), |(p k).toReal - (q k).toReal| := by
      rw [show s = (Finset.range (m + 1)).filter (fun k => k ∈ A) by rfl]
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum ?_
      intro k hk
      by_cases hkA : k ∈ A
      · simp [hkA]
      · simp [hkA]
    have hsub :
        (∑ k ∈ s, (p k).toReal) - ∑ k ∈ s, (q k).toReal =
          ∑ k ∈ s, ((p k).toReal - (q k).toReal) := by
      rw [← Finset.sum_sub_distrib]
    rw [hsub]
    exact le_trans hsum hfilter_le
  -- Combine the prefix/tail decomposition with the triangle inequality.
  calc
    |(p.toMeasure A).toReal - (q.toMeasure A).toReal|
        = |((p.toMeasure (A \ B)).toReal + (p.toMeasure (A ∩ B)).toReal) -
            ((q.toMeasure (A \ B)).toReal + (q.toMeasure (A ∩ B)).toReal)| := by
            rw [hp_split, hq_split]
    _ = |((p.toMeasure (A \ B)).toReal - (q.toMeasure (A \ B)).toReal) +
          ((p.toMeasure (A ∩ B)).toReal - (q.toMeasure (A ∩ B)).toReal)| := by ring
    _ ≤ |(p.toMeasure (A \ B)).toReal - (q.toMeasure (A \ B)).toReal| +
          |(p.toMeasure (A ∩ B)).toReal - (q.toMeasure (A ∩ B)).toReal| := by
          simpa [Real.norm_eq_abs] using
            (norm_add_le
              ((p.toMeasure (A \ B)).toReal - (q.toMeasure (A \ B)).toReal)
              ((p.toMeasure (A ∩ B)).toReal - (q.toMeasure (A ∩ B)).toReal))
    _ ≤ ((p.toMeasure {k : ℕ | m < k}).toReal + (q.toMeasure {k : ℕ | m < k}).toReal) +
          ∑ k ∈ Finset.range (m + 1), |(p k).toReal - (q k).toReal| := by
          gcongr
    _ = (∑ k ∈ Finset.range (m + 1), |(p k).toReal - (q k).toReal|) +
          ((p.toMeasure {k : ℕ | m < k}).toReal + (q.toMeasure {k : ℕ | m < k}).toReal) := by
          ring

/-- Convergence of the singleton masses implies setwise convergence on every
subset of `ℕ`. -/
theorem setwiseConvergesTo_of_massConvergesTo (μn : ℕ → PMF ℕ) (μ : PMF ℕ) :
    MassConvergesTo μn μ → SetwiseConvergesTo μn μ := by
  intro hmass A
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hμsum :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (μ k).toReal) atTop (𝓝 1) := by
    -- The prefix masses of `μ` exhaust the total mass `1`.
    simpa [tsum_toReal_eq_one] using
      ((ENNReal.summable_toReal μ.tsum_coe_ne_top).hasSum.tendsto_sum_nat)
  rw [Metric.tendsto_atTop] at hμsum
  rcases hμsum (ε / 4) (by positivity) with ⟨m, hm⟩
  have hμtail_lt : ((μ.toMeasure {k : ℕ | m < k}).toReal) < ε / 4 := by
    -- Choose the cutoff so that the target law has small tail above `m`.
    have hdist := hm (m + 1) (Nat.le_succ m)
    have habs :
        |1 - ∑ k ∈ Finset.range (m + 1), (μ k).toReal| < ε / 4 := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    have hnonneg :
        0 ≤ 1 - ∑ k ∈ Finset.range (m + 1), (μ k).toReal := by
      rw [← tail_measure_toReal_eq_one_sub_prefix]
      exact ENNReal.toReal_nonneg
    simpa [tail_measure_toReal_eq_one_sub_prefix, abs_of_nonneg hnonneg] using habs
  have herror :
      Tendsto
        (fun n ↦ ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal|)
        atTop (𝓝 0) := by
    -- The finite prefix of singleton errors tends to zero termwise and hence as a finite sum.
    have hterm :
        ∀ k ∈ Finset.range (m + 1),
          Tendsto (fun n ↦ |((μn n) k).toReal - (μ k).toReal|) atTop (𝓝 0) := by
      intro k hk
      have hk' :
          Tendsto (fun n ↦ ((μn n) k).toReal - (μ k).toReal) atTop (𝓝 0) := by
        simpa using
          (hmass k).sub
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (μ k).toReal) atTop (𝓝 ((μ k).toReal)))
      simpa using hk'.abs
    simpa using tendsto_finsetSum (Finset.range (m + 1)) hterm
  rw [Metric.tendsto_atTop] at herror
  rcases herror (ε / 4) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have herror_lt :
      ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| < ε / 4 := by
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| := by
      exact Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hsum_nonneg] using hN n hn
  have hprefix_diff_le :
      |∑ k ∈ Finset.range (m + 1), (((μn n) k).toReal - (μ k).toReal)| ≤
        ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| := by
    simpa using
      (Finset.abs_sum_le_sum_abs (fun k ↦ ((μn n) k).toReal - (μ k).toReal) (Finset.range (m + 1)))
  have hμn_tail_lt : (((μn n).toMeasure {k : ℕ | m < k}).toReal) < ε / 2 := by
    -- The approximating tail is controlled by the target tail plus the prefix mass error.
    have htail_eq :
        (((μn n).toMeasure {k : ℕ | m < k}).toReal) =
          1 - ∑ k ∈ Finset.range (m + 1), ((μn n) k).toReal := by
      simpa using tail_measure_toReal_eq_one_sub_prefix (μn n) m
    have hprefix_tail :
        (((μn n).toMeasure {k : ℕ | m < k}).toReal) - ((μ.toMeasure {k : ℕ | m < k}).toReal) =
          ∑ k ∈ Finset.range (m + 1), ((μ k).toReal - ((μn n) k).toReal) := by
      rw [htail_eq, tail_measure_toReal_eq_one_sub_prefix]
      have hsum_sub :
          (∑ k ∈ Finset.range (m + 1), ((μ k).toReal - ((μn n) k).toReal)) =
            (∑ k ∈ Finset.range (m + 1), (μ k).toReal) -
              ∑ k ∈ Finset.range (m + 1), ((μn n) k).toReal := by
        rw [Finset.sum_sub_distrib]
      rw [hsum_sub]
      ring
    have htail_diff_le :
        |(((μn n).toMeasure {k : ℕ | m < k}).toReal) - ((μ.toMeasure {k : ℕ | m < k}).toReal)| ≤
          ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| := by
      calc
        |(((μn n).toMeasure {k : ℕ | m < k}).toReal) - ((μ.toMeasure {k : ℕ | m < k}).toReal)| =
            |∑ k ∈ Finset.range (m + 1), ((μ k).toReal - ((μn n) k).toReal)| := by
              rw [hprefix_tail]
        _ ≤ ∑ k ∈ Finset.range (m + 1), |(μ k).toReal - ((μn n) k).toReal| := by
              simpa using
                (Finset.abs_sum_le_sum_abs (fun k ↦ (μ k).toReal - ((μn n) k).toReal)
                  (Finset.range (m + 1)))
        _ = ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              rw [abs_sub_comm]
    have htail_le :
        (((μn n).toMeasure {k : ℕ | m < k}).toReal) ≤
          ((μ.toMeasure {k : ℕ | m < k}).toReal) +
            ∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal| := by
      have := abs_le.mp htail_diff_le
      linarith
    linarith
  have hmain_le := setwise_cutoff_measureReal_bound (μn n) μ A m
  have hmain_lt :
      |(((μn n).toMeasure A).toReal) - ((μ.toMeasure A).toReal)| < ε := by
    have hbound :
        |(((μn n).toMeasure A).toReal) - ((μ.toMeasure A).toReal)| ≤
          (∑ k ∈ Finset.range (m + 1), |((μn n) k).toReal - (μ k).toReal|) +
            ((((μn n).toMeasure {k : ℕ | m < k}).toReal) +
              ((μ.toMeasure {k : ℕ | m < k}).toReal)) := hmain_le
    linarith
  simpa [Real.dist_eq] using hmain_lt

end PMF
