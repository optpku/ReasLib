/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditioning on events

The lemmas give conditional probabilities for subsets and complements, and
describe the zero measure obtained by conditioning on a null event. A
countable measurable partition of full probability gives the law of total
probability and Bayes' formula. The real-valued conditional probability of an
event is also the average of its indicator over the conditioning set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-- Conditioning a measure `μ` on a measurable set `s` gives mass `μ t / μ s`
to each subset `t` of `s`. -/
theorem cond_apply_of_subset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {s t : Set Ω} (hs : MeasurableSet s) (hts : t ⊆ s) :
    μ[|s] t = μ t / μ s := by
  simpa [ENNReal.div_eq_inv_mul, Set.inter_eq_right.2 hts] using cond_apply hs μ t

/-- For a finite measure `μ`, the conditional probability of the complement of a
measurable event `A` given a set `C` of nonzero mass is one minus the conditional
probability of `A` given `C`. -/
theorem cond_compl_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A C : Set Ω} (hA : MeasurableSet A) (hC : μ C ≠ 0) :
    μ[Aᶜ | C] = 1 - μ[A | C] := by
  have h_univ : μ[|C] Set.univ = 1 :=
    isProbabilityMeasure_iff.mp (cond_isProbabilityMeasure hC)
  change μ[|C] Aᶜ = 1 - μ[|C] A
  rw [measure_compl hA (measure_ne_top μ[|C] A), h_univ]

/-- If a set `B` has zero mass under `P`, every extended nonnegative real `c` satisfies
`c * P B = P (B ∩ A)` for every set `A`. Both sides are zero, so the equation leaves
the coefficient undetermined. -/
theorem mul_measure_eq_inter_of_null {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {A B : Set Ω} (hB : P B = 0) (c : ℝ≥0∞) :
    c * P B = P (B ∩ A) := by
  simpa only [hB, mul_zero] using (measure_inter_null_of_null_left A hB).symm

/-- If a set `B` has zero mass under `P`, the conditioned measure `P[|B]` is zero,
so the conditional probability `P[A | B]` is zero for every set `A`. -/
theorem cond_apply_eq_zero_of_null {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {A B : Set Ω} (hB : P B = 0) :
    P[A | B] = 0 := by
  simpa using congrArg (fun ν : Measure Ω ↦ ν A) (cond_eq_zero_of_meas_eq_zero hB)

/-- The countable law of total probability. For a countable family of pairwise disjoint
measurable sets `B i` whose union has probability one, the probability of a measurable
event `A` is the sum of the conditional probabilities `P[A | B i]` weighted by `P (B i)`. -/
theorem measure_eq_tsum_cond_mul {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (B : ι → Set Ω)
    (hA : MeasurableSet A)
    (hB : ∀ i, MeasurableSet (B i))
    (h_disjoint : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (h_cover : P (⋃ i, B i) = 1) :
    P A = ∑' i, P[A | B i] * P (B i) := by
  have h_union_meas : MeasurableSet (⋃ i, B i) := MeasurableSet.iUnion hB
  -- First replace `A` by its intersection with the full-measure union of the partition pieces.
  have h_cover_ae : (⋃ i, B i) =ᵐ[P] Set.univ :=
    (ae_eq_univ_iff_measure_eq h_union_meas.nullMeasurableSet).2
      (h_cover.trans (measure_univ (μ := P)).symm)
  have h_inter_eq : P A = P (A ∩ ⋃ i, B i) := by
    exact (measure_congr (inter_ae_eq_left_of_ae_eq_univ h_cover_ae)).symm
  -- The family `A ∩ B i` stays pairwise disjoint because each term is contained in `B i`.
  have h_disjoint_inter : Pairwise fun i j ↦ Disjoint (A ∩ B i) (A ∩ B j) := by
    intro i j hij
    exact (h_disjoint hij).mono Set.inter_subset_right Set.inter_subset_right
  calc
    P A = P (A ∩ ⋃ i, B i) := h_inter_eq
    -- Rewrite the event as the union of the partition pieces inside `A`.
    _ = P (⋃ i, A ∩ B i) := by rw [Set.inter_iUnion]
    -- Countable additivity applies to the measurable pairwise disjoint family `A ∩ B i`.
    _ = ∑' i, P (A ∩ B i) := measure_iUnion h_disjoint_inter fun i ↦ hA.inter (hB i)
    -- Conditional multiplication identifies each intersection mass with its weighted term.
    _ = ∑' i, P[A | B i] * P (B i) := by
      refine tsum_congr fun i ↦ ?_
      simpa only [Set.inter_comm A (B i)] using (cond_mul_eq_inter (hB i) A P).symm

/-- Bayes' formula for a measurable event `A` and a countable family of pairwise disjoint
measurable sets `B i` whose union has probability one. The conditional probability
`P[B k | A]` is the weight `P[A | B k] * P (B k)` divided by the sum of all such weights. -/
theorem cond_eq_mul_div_tsum_cond_mul {Ω : Type u} [MeasurableSpace Ω] {I : Type v} [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hcover : P (⋃ i, B i) = 1) (k : I) :
    P[B k | A] = (P[A | B k] * P (B k)) / (∑' i, P[A | B i] * P (B i)) := by
  have htotal : P A = ∑' i, P[A | B i] * P (B i) :=
    measure_eq_tsum_cond_mul P A B hA hB hdisj hcover
  calc
    P[B k | A] = (P A)⁻¹ * P[A | B k] * P (B k) := cond_eq_inv_mul_cond_mul hA (hB k) P
    _ = (P[A | B k] * P (B k)) / (∑' i, P[A | B i] * P (B i)) := by
      rw [ENNReal.div_eq_inv_mul, ← htotal, mul_assoc]

end ProbabilityTheory

noncomputable section

open scoped MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Averaging the indicator of a measurable event over the conditioning
fiber set `s` gives the scalar conditional probability of that event under `μ[|s]`. -/
lemma setAverage_indicator_eq_condReal
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s t : Set Ω} (ht : MeasurableSet t) :
    ⨍ x in s, t.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = (μ[|s]).real t := by
  by_cases hs0 : μ s = 0
  · -- Proof comment: when the conditioning event has zero mass, both the normalized average and
    -- the conditional probability are definitionally zero.
    have hcond0 : μ[|s] = 0 := ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hs0
    have hsreal0 : μ.real s = 0 := by
      simp [MeasureTheory.measureReal_def, hs0]
    simp [MeasureTheory.setAverage_eq, hsreal0, hcond0]
  · -- Proof comment: otherwise both sides reduce to the same normalized mass
    -- `μ(s ∩ t) / μ(s)`.
    have hIndicator :
        ∫ x in s, t.indicator (fun _ ↦ (1 : ℝ)) x ∂μ =
          ∫ x in s ∩ t, (fun _ ↦ (1 : ℝ)) x ∂μ := by
      exact MeasureTheory.setIntegral_indicator ht
    rw [MeasureTheory.setAverage_eq,
      hIndicator,
      MeasureTheory.setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one,
      MeasureTheory.measureReal_def]
    change (μ s).toReal⁻¹ * μ.real (s ∩ t) = ((μ[|s]) t).toReal
    rw [ProbabilityTheory.cond_apply' ht μ]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, MeasureTheory.measureReal_def]

end ProbabilityTheory

end
