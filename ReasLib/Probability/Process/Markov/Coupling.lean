/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.Kernel.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Markov couplings

A coupling of a transition matrix realizes the associated chain in both
coordinates under each starting pair. Success means that the probability
of any disagreement at or after time `n` tends to zero, which also forces
the disagreement probability at time `n` to vanish in the limit. Swapping
the coordinates and their starting states preserves success. For an
observable bounded in absolute value by `R`, its expected absolute
difference across the two coordinates is bounded by `2 * R` times their
disagreement probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory Filter
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

/-- A bivariate process with values in `E × E` is a Markov coupling for the transition matrix `p`
if each coordinate process is a Markov chain with transition matrix `p` under every starting law
`P (x, y)`. -/
structure IsMarkovCoupling (p : E → E → ℝ≥0∞) (P : E × E → ProbabilityMeasure Ω)
    (Z : ℕ → Ω → E × E) : Prop where
  /-- For each fixed `y`, the first coordinate process realizes the kernel semigroup
  `n ↦ discreteMatrixKernel p ^ n`. -/
  fst_realization : ∀ y : E,
    IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n)
      (fun x ↦ P (x, y)) (fun n ω ↦ (Z n ω).1)
  /-- For each fixed `x`, the second coordinate process realizes the kernel semigroup
  `n ↦ discreteMatrixKernel p ^ n`. -/
  snd_realization : ∀ x : E,
    IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n)
      (fun y ↦ P (x, y)) (fun n ω ↦ (Z n ω).2)

/-- Exchanging the coordinates of a Markov coupling and reversing the starting pair in the laws
gives a Markov coupling for the same transition matrix. -/
def IsMarkovCoupling.swap {p : E → E → ℝ≥0∞} {P : E × E → ProbabilityMeasure Ω}
    {Z : ℕ → Ω → E × E} (h : IsMarkovCoupling p P Z) :
    IsMarkovCoupling p (fun xy ↦ P xy.swap) (fun n ω ↦ (Z n ω).swap) where
  fst_realization := h.snd_realization
  snd_realization := h.fst_realization

/-- A Markov coupling for `p` is successful if under every starting law `P (x, y)` the
probability of a disagreement at some time `m ≥ n` tends to zero as `n` tends to infinity. -/
structure IsSuccessfulMarkovCoupling (p : E → E → ℝ≥0∞)
    (P : E × E → ProbabilityMeasure Ω) (Z : ℕ → Ω → E × E) : Prop
    extends IsMarkovCoupling p P Z where
  /-- For every initial pair `(x, y)`, the probability of a disagreement at or after time `n`
  tends to zero as `n` tends to infinity. -/
  tail_disagreement_tendsto_zero : ∀ x y : E,
    Tendsto
      (fun n ↦
        (P (x, y) : Measure Ω) (⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}))
      atTop (nhds 0)

/-- Exchanging the coordinates of a successful coupling and reversing the starting pair in the
laws preserves success because the disagreement events are unchanged. -/
def IsSuccessfulMarkovCoupling.swap {p : E → E → ℝ≥0∞}
    {P : E × E → ProbabilityMeasure Ω} {Z : ℕ → Ω → E × E}
    (h : IsSuccessfulMarkovCoupling p P Z) :
    IsSuccessfulMarkovCoupling p (fun xy ↦ P xy.swap) (fun n ω ↦ (Z n ω).swap) where
  toIsMarkovCoupling := h.toIsMarkovCoupling.swap
  tail_disagreement_tendsto_zero x y := by
    change Tendsto
      (fun n ↦ (P (y, x) : Measure Ω) (⋃ m ≥ n, {ω | (Z m ω).2 ≠ (Z m ω).1}))
      atTop (nhds 0)
    simpa only [ne_comm] using h.tail_disagreement_tendsto_zero y x

/-- The transition matrix `p` admits a successful coupling if some measurable sample space
supports a successful Markov coupling for `p`. -/
structure HasSuccessfulCoupling (p : E → E → ℝ≥0∞) : Prop where
  /-- One sample space, family of starting laws, and process witness success for all starting
  pairs. -/
  exists_successfulCoupling :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : E × E → ProbabilityMeasure Ω)
      (Z : ℕ → Ω → E × E), IsSuccessfulMarkovCoupling p P Z

/-- A successful Markov coupling with starting laws `P` and process `Z` witnesses that the
transition matrix `p` admits a successful coupling. -/
def HasSuccessfulCoupling.ofCoupling {p : E → E → ℝ≥0∞}
    (P : E × E → ProbabilityMeasure Ω) (Z : ℕ → Ω → E × E)
    (h : IsSuccessfulMarkovCoupling p P Z) : HasSuccessfulCoupling.{u, v} p :=
  ⟨⟨Ω, inferInstance, P, Z, h⟩⟩

/-- Under a successful Markov coupling, the probability that its coordinates disagree at time
`n` tends to zero for each pair of starting states. -/
lemma successfulCoupling_disagreementProb_tendsto_zero
    {p : E → E → ℝ≥0∞}
    {P : E × E → ProbabilityMeasure Ω} {Z : ℕ → Ω → E × E}
    (hsuccess : IsSuccessfulMarkovCoupling p P Z) (x y : E) :
    Tendsto
      (fun n ↦ (P (x, y) : Measure Ω) {ω | (Z n ω).1 ≠ (Z n ω).2})
      atTop (nhds 0) := by
  let μ : Measure Ω := (P (x, y) : Measure Ω)
  let tailDisagreement : ℕ → Set Ω :=
    fun n ↦ ⋃ m ≥ n, {ω | (Z m ω).1 ≠ (Z m ω).2}
  have hmono :
      ∀ n, μ {ω | (Z n ω).1 ≠ (Z n ω).2} ≤ μ (tailDisagreement n) := by
    intro n
    refine measure_mono ?_
    intro ω hω
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨le_rfl, hω⟩⟩
  -- The time-`n` disagreement event sits inside the tail event by choosing the witness `m = n`,
  -- so the fixed-time probabilities are squeezed by the tail probabilities that already converge.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hsuccess.tail_disagreement_tendsto_zero x y) (fun _ ↦ zero_le) ?_
  intro n
  simpa [μ, tailDisagreement] using hmono n

/-- For two measurable coordinates and an observable bounded in absolute value by `R`, the
integral of the absolute observable difference is at most `2 * R` times the measure of
coordinate disagreement, provided the measure is finite and the difference is integrable. -/
lemma integral_abs_coordDifference_le_twoMul_disagreementProb
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : E → ℝ} {X Y : Ω → E} {R : ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hR : 0 ≤ R)
    (hbound : ∀ z : E, |f z| ≤ R)
    (hintegrable : Integrable (fun ω ↦ f (X ω) - f (Y ω)) μ) :
    μ[fun ω ↦ |f (X ω) - f (Y ω)|] ≤ (2 * R) * μ.real {ω | X ω ≠ Y ω} := by
  let supportSet : Set Ω := {ω | f (X ω) - f (Y ω) ≠ 0}
  have hsupportSet : MeasurableSet supportSet := by
    have hdiffMeas : Measurable fun ω ↦ f (X ω) - f (Y ω) :=
      ((Measurable.of_discrete : Measurable f).comp hX).sub
        ((Measurable.of_discrete : Measurable f).comp hY)
    have hzeroSet : MeasurableSet {ω | f (X ω) - f (Y ω) = 0} :=
      measurableSet_eq_fun hdiffMeas measurable_const
    convert hzeroSet.compl using 1
    ext ω
    simp [supportSet]
  have hindicator :
      Integrable (supportSet.indicator (fun _ : Ω ↦ (2 * R : ℝ))) μ :=
    (integrable_const (2 * R)).indicator hsupportSet
  have hsupport_subset : supportSet ⊆ {ω | X ω ≠ Y ω} := by
    intro ω hω
    intro hXY
    exact hω (by simp [hXY])
  have hpointwise :
      ∀ ω, |f (X ω) - f (Y ω)| ≤ supportSet.indicator (fun _ : Ω ↦ (2 * R : ℝ)) ω := by
    intro ω
    by_cases hω : f (X ω) - f (Y ω) ≠ 0
    · -- On the support of the difference, bound the difference by the sum of the two uniform
      -- bounds.
      simp [supportSet, hω]
      calc
        |f (X ω) - f (Y ω)| ≤ |f (X ω)| + |f (Y ω)| := by
          simpa [sub_eq_add_neg, abs_neg] using (norm_add_le (f (X ω)) (-f (Y ω)))
        _ ≤ R + R := add_le_add (hbound (X ω)) (hbound (Y ω))
        _ = 2 * R := (two_mul R).symm
    · -- Off the support, the absolute difference already vanishes.
      simp [supportSet, not_not.mp hω]
  have hsupportReal_le :
      μ.real supportSet ≤ μ.real {ω | X ω ≠ Y ω} := by
    exact ENNReal.toReal_mono (measure_ne_top μ {ω | X ω ≠ Y ω}) (measure_mono hsupport_subset)
  -- Compare the absolute difference with the indicator bound pointwise, then integrate the
  -- indicator explicitly.
  calc
    μ[fun ω ↦ |f (X ω) - f (Y ω)|]
      ≤ ∫ ω, supportSet.indicator (fun _ : Ω ↦ (2 * R : ℝ)) ω ∂μ := by
          exact integral_mono_ae hintegrable.norm hindicator (Filter.Eventually.of_forall hpointwise)
    _ = (2 * R) * μ.real supportSet := by
          rw [integral_indicator_const (2 * R) hsupportSet, smul_eq_mul, mul_comm]
    _ ≤ (2 * R) * μ.real {ω | X ω ≠ Y ω} := by
          exact mul_le_mul_of_nonneg_left hsupportReal_le (mul_nonneg zero_le_two hR)

end ProbabilityTheory
