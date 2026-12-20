/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.FiniteAlphabet
public import ReasLib.Probability.EmpiricalLaw
import Mathlib.Tactic.Ring

/-!
# Empirical means for finite alphabets

A vector assigned to each letter of a finite alphabet turns the first `n + 1`
observations into a vector-valued empirical mean. This mean is the first moment
of the empirical distribution of the observed letters. Its law is therefore
the pushforward of the empirical-measure law by the first-moment map, so the
probability of a measurable set of means is the probability of its preimage.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The `0`-based partial sum of the vectors `v (X 0), …, v (X n)`. -/
@[expose] def finiteAlphabetPartialSum {Ω : Type u} [MeasurableSpace Ω] {α : Type v} [MeasurableSpace α]
    {d : ℕ} (v : α → Fin d → ℝ) (X : ℕ → Ω → α) (n : ℕ) : Ω → Fin d → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range (n + 1), v (X i ω)

/-- The empirical mean of the first `n + 1` variables with zero-based indexing. -/
@[expose] def finiteAlphabetEmpiricalMean {Ω : Type u} [MeasurableSpace Ω] {α : Type v} [MeasurableSpace α]
    {d : ℕ} (v : α → Fin d → ℝ) (X : ℕ → Ω → α) (n : ℕ) : Ω → Fin d → ℝ :=
  fun ω ↦ (n + 1 : ℝ)⁻¹ • finiteAlphabetPartialSum v X n ω

/-- Expanding `finiteAlphabetEmpiricalMean v X n` gives the normalized `0`-based partial sum
`(n + 1)⁻¹ ∑_{i=0}^n v (X i)`. -/
theorem finiteAlphabetEmpiricalMean_apply {Ω : Type u} [MeasurableSpace Ω] {α : Type v}
    [MeasurableSpace α] {d : ℕ} (v : α → Fin d → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    finiteAlphabetEmpiricalMean v X n ω =
      (n + 1 : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), v (X i ω) := by
  rfl

/-- The empirical mean map of a finite-alphabet sequence is a.e.-measurable under the reference
probability measure. -/
theorem finiteAlphabetEmpiricalMean_aemeasurable {Ω : Type u} [MeasurableSpace Ω] {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Finite α]
    (P : ProbabilityMeasure Ω) (v : α → Fin d → ℝ) (X : ℕ → Ω → α)
    (hXmeas : ∀ n, AEMeasurable (X n) (P : Measure Ω)) (n : ℕ) :
    AEMeasurable (finiteAlphabetEmpiricalMean v X n) (P : Measure Ω) := by
  have hv : Measurable v := measurable_of_countable v
  have hPartial :
      AEMeasurable (finiteAlphabetPartialSum v X n) (P : Measure Ω) := by
    unfold finiteAlphabetPartialSum
    exact (Finset.range (n + 1)).aemeasurable_fun_sum fun i _ ↦
      hv.comp_aemeasurable (hXmeas i)
  unfold finiteAlphabetEmpiricalMean
  exact hPartial.const_smul ((n + 1 : ℝ)⁻¹)

/-- The law of the empirical mean of the first `n + 1` variables. -/
@[expose] def finiteAlphabetEmpiricalMeanLaw {Ω : Type u} [MeasurableSpace Ω] {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (P : ProbabilityMeasure Ω) (v : α → Fin d → ℝ) (X : ℕ → Ω → α)
    (hXmeas : ∀ n, AEMeasurable (X n) (P : Measure Ω)) (n : ℕ) :
    ProbabilityMeasure (Fin d → ℝ) :=
  P.mapAEMeasurable (finiteAlphabetEmpiricalMean_aemeasurable P v X hXmeas n)

/-- Summing a weight against the empirical histogram of a finite word
recovers the corresponding sample sum. -/
private theorem weightedEmpiricalCount_sum {α : Type v} [Fintype α] [DecidableEq α]
    (f : α → ℝ) {n : ℕ} (x : Fin (n + 1) → α) :
    ∑ a, (empiricalCount (n + 1) x a : ℝ) * f a = ∑ i : Fin (n + 1), f (x i) := by
  classical
  -- rewrite each histogram weight as a sum over the corresponding fiber, then use
  -- the standard fiberwise summation identity.
  calc
    ∑ a, (empiricalCount (n + 1) x a : ℝ) * f a
        = ∑ a, ∑ _i : {i // x i = a}, f a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [empiricalCount, nsmul_eq_mul, mul_comm]
    _ = ∑ i : Fin (n + 1), f (x i) := by
          simpa using (Fintype.sum_fiberwise' x f)

/-- Taking the first moment of the empirical distribution gives the
empirical mean of the realized vectors. -/
theorem finiteAlphabetFirstMoment_empiricalDistribution_eq_empiricalMean
    {Ω : Type u} [MeasurableSpace Ω] {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (v : α → Fin d → ℝ)
    (Y : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    finiteAlphabetFirstMoment v (empiricalDistribution (Nat.succPNat n) (fun i ↦ Y i) ω) =
      finiteAlphabetEmpiricalMean v Y n ω := by
  classical
  ext i
  rw [finiteAlphabetFirstMoment, finiteAlphabetEmpiricalMean_apply, Pi.smul_apply]
  -- each singleton mass of the empirical distribution is a normalized count, so
  -- the first-moment sum collapses to the average of the observed coordinates.
  have hMass :
      ∀ a : α,
        (((empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω) {a} : NNReal) : ℝ) =
          (n + 1 : ℝ)⁻¹ *
            (empiricalCount (n + 1) (fun j : Fin (n + 1) ↦ Y j ω) a : ℝ) := by
    intro a
    have hApply :
        (empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω : Measure α) {a} =
          ((empiricalCount (n + 1) (fun j : Fin (n + 1) ↦ Y j ω) a : ℕ) : ENNReal) /
            ((n + 1 : ℕ) : ENNReal) := by
      exact empiricalDistributionTuple_apply_singleton (n := Nat.succPNat n)
        (fun j ↦ Y j ω) a
    have hReal :
        ((empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω : Measure α) {a}).toReal =
          (n + 1 : ℝ)⁻¹ *
            (empiricalCount (n + 1) (fun j : Fin (n + 1) ↦ Y j ω) a : ℝ) := by
      rw [hApply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm]
    have hMeasureReal :
        ((empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω : Measure α) {a}).toReal =
          (((empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω) {a} : NNReal) : ℝ) := by
      exact ProbabilityMeasure.measureReal_eq_coe_coeFn
        (empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω) {a}
    exact hMeasureReal.symm.trans hReal
  calc
    ∑ a, (((empiricalDistribution (Nat.succPNat n) (fun j ↦ Y j) ω) {a} : NNReal) : ℝ) * v a i
        = ∑ a,
            ((n + 1 : ℝ)⁻¹ *
              (empiricalCount (n + 1) (fun j : Fin (n + 1) ↦ Y j ω) a : ℝ)) * v a i := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hMass a]
    _ = (n + 1 : ℝ)⁻¹ *
          ∑ a, (empiricalCount (n + 1) (fun j : Fin (n + 1) ↦ Y j ω) a : ℝ) * v a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
    _ = (n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), v (Y j ω) i := by
          rw [weightedEmpiricalCount_sum (f := fun a ↦ v a i)
            (x := fun j : Fin (n + 1) ↦ Y j ω)]
    _ = (n + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1), v (Y j ω) i := by
          rw [← Fin.sum_univ_eq_sum_range]
    _ = ((n + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.range (n + 1), v (Y j ω)) i := by
          simp [Pi.smul_apply]

/-- Replacing the sample sequence coordinatewise by an a.e.-equal
version preserves the law of each empirical mean. -/
theorem finiteAlphabetEmpiricalMeanLaw_congr_ae {Ω : Type u} [MeasurableSpace Ω] {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (P : ProbabilityMeasure Ω) (v : α → Fin d → ℝ)
    (X Y : ℕ → Ω → α)
    (hXmeas : ∀ n, AEMeasurable (X n) (P : Measure Ω))
    (hYmeas : ∀ n, AEMeasurable (Y n) (P : Measure Ω))
    (hXY : ∀ n, X n =ᵐ[(P : Measure Ω)] Y n) :
    ∀ n, finiteAlphabetEmpiricalMeanLaw P v X hXmeas n =
      finiteAlphabetEmpiricalMeanLaw P v Y hYmeas n := by
  intro n
  have hSumAe :
      (fun ω ↦ ∑ i ∈ Finset.range (n + 1), v (X i ω)) =ᵐ[(P : Measure Ω)]
        fun ω ↦ ∑ i ∈ Finset.range (n + 1), v (Y i ω) := by
    -- equality of the sample coordinates propagates through the finite prefix sum.
    induction n with
    | zero =>
        filter_upwards [hXY 0] with ω hω
        simp [hω]
    | succ n ih =>
        filter_upwards [ih, hXY (n + 1)] with ω hsum hcoord
        simp [Finset.sum_range_succ, hsum, hcoord]
  have hMeanAe :
      finiteAlphabetEmpiricalMean v X n =ᵐ[(P : Measure Ω)] finiteAlphabetEmpiricalMean v Y n := by
    -- scaling the equal prefix sums by the deterministic factor `(n + 1)⁻¹`
    -- preserves the a.e. equality.
    filter_upwards [hSumAe] with ω hω
    simp [finiteAlphabetEmpiricalMean_apply, hω]
  apply ProbabilityMeasure.toMeasure_injective
  -- pushforwards of a measure along a.e.-equal maps coincide.
  simpa [finiteAlphabetEmpiricalMeanLaw] using Measure.map_congr hMeanAe

/-- Evaluating the empirical-mean law on a measurable set is the same as
evaluating the empirical-measure law on the corresponding first-moment preimage. -/
theorem finiteAlphabetEmpiricalMeanLaw_apply_eq_empiricalMeasureLaw_preimage
    {Ω : Type u} [MeasurableSpace Ω] {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]
    {d : ℕ} [Fintype α] (P : ProbabilityMeasure Ω) (v : α → Fin d → ℝ)
    (Y : ℕ → Ω → α) (hYmeas : ∀ n, Measurable (Y n))
    (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) (n : ℕ) :
    ((finiteAlphabetEmpiricalMeanLaw P v Y (fun n ↦ (hYmeas n).aemeasurable) n :
        Measure (Fin d → ℝ)) s) =
      ((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n : Measure (ProbabilityMeasure α))
        ((finiteAlphabetFirstMoment v) ⁻¹' s)) := by
  have hPreimage :
      MeasurableSet ((finiteAlphabetFirstMoment v) ⁻¹' s) :=
    (measurable_finiteAlphabetFirstMoment (v := v)) hs
  -- rewrite both laws as pushforwards of `P` and identify the two preimages using
  -- the empirical-distribution/empirical-mean normalization lemma.
  calc
    ((finiteAlphabetEmpiricalMeanLaw P v Y (fun n ↦ (hYmeas n).aemeasurable) n :
        Measure (Fin d → ℝ)) s)
        = (P : Measure Ω) ((finiteAlphabetEmpiricalMean v Y n) ⁻¹' s) := by
            rw [finiteAlphabetEmpiricalMeanLaw]
            simpa using
              (ProbabilityMeasure.map_apply'
                P
                (finiteAlphabetEmpiricalMean_aemeasurable P v Y
                  (fun n ↦ (hYmeas n).aemeasurable) n)
                hs)
    _ = (P : Measure Ω)
          ((fun ω ↦ empiricalDistribution (Nat.succPNat n) (fun i ↦ Y i) ω) ⁻¹'
            ((finiteAlphabetFirstMoment v) ⁻¹' s)) := by
            congr 1
            ext ω
            change
              finiteAlphabetEmpiricalMean v Y n ω ∈ s ↔
                finiteAlphabetFirstMoment v
                    (empiricalDistribution (Nat.succPNat n) (fun i ↦ Y i) ω) ∈ s
            rw [finiteAlphabetFirstMoment_empiricalDistribution_eq_empiricalMean
              (v := v) (Y := Y) (n := n) (ω := ω)]
    _ = ((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n : Measure (ProbabilityMeasure α))
          ((finiteAlphabetFirstMoment v) ⁻¹' s)) := by
            rw [empiricalMeasureLaw_def]
            symm
            simpa using
              (ProbabilityMeasure.map_apply'
                ⟨(P : Measure Ω), inferInstance⟩
                (measurable_empiricalMeasure Y hYmeas n).aemeasurable
                hPreimage)

end ProbabilityTheory
