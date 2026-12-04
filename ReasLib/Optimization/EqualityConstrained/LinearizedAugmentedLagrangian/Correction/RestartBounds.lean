/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StochasticExit
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.CorrectionRestart
public import ReasLib.MeasureTheory.Integral.Countable
public import Mathlib.Probability.Independence.Integration

/-!
# Geometric bounds for corrected safeguarded restarts

An attempt fails when its path violates a localization test through
the horizon. The failure event is pulled back from a measurable set
of attempt records, so independence of those records gives independence
of the failure events.

If each failure probability is at most `confidence` with
`0 < confidence < 1`, the probability of needing more than `t` attempts
is at most `confidence ^ t`. The restart terminates almost surely and
the expected number of attempts is at most `1 / (1 - confidence)`.
-/

public section

open Filter MeasureTheory Topology
open scoped BigOperators ENNReal InnerProductSpace LALM NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
namespace SafeguardedRestart

open StochasticRun.Localization

variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}

open SPIDER.Correction

/-- The complete observable record of one corrected
restart attempt. -/
private abbrev AttemptObservable (Ξ : Type u) (n m : ℕ) :=
  ℕ × ((ℕ → ℕ → Ξ) ×
    (ℕ → EuclideanSpace ℝ (Fin n)) ×
    (ℕ → EuclideanSpace ℝ (Fin m)) ×
    (ℕ → EuclideanSpace ℝ (Fin n)))

/-- Corrected attempt records whose point trajectory
fails at least one safeguard test. -/
private def attemptFailureRecords
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (AttemptObservable Ξ n m) :=
  {z | ∀ j ∈ Finset.Icc 1 K, z.2.2.1 j ∈ X}ᶜ

/-- The corrected record-level failure event is
measurable. -/
private lemma measurableSet_attemptFailureRecords
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : MeasurableSet X) :
    MeasurableSet (attemptFailureRecords (Ξ := Ξ) (m := m) K X) := by
  -- Assemble finite coordinate membership and then complement the success event.
  have hcoordinate (j : ℕ) : MeasurableSet
      {z : AttemptObservable Ξ n m | z.2.2.1 j ∈ X} :=
    hX.preimage (measurable_pi_apply j |>.comp measurable_snd.snd.fst)
  have hsuccess : MeasurableSet
      {z : AttemptObservable Ξ n m | ∀ j ∈ Finset.Icc 1 K, z.2.2.1 j ∈ X} := by
    induction Finset.Icc 1 K using Finset.induction with
    | empty =>
        simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
          Set.setOf_true, MeasurableSet.univ]
    | insert a s ha hs =>
        simpa only [Finset.forall_mem_insert, Set.setOf_and] using
          (hcoordinate a).inter hs
  exact hsuccess.compl

/-- Pulling corrected record failure back along an
attempt observable gives the corresponding attempt-failure event. -/
private lemma attemptFailureRecords_preimage
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (i : ℕ) :
    (fun omega ↦
      (restart.outputIndex i omega,
        fun k j ↦ (restart.attempt i).sample k j omega,
        fun k ↦ (restart.attempt i).point k omega,
        fun k ↦ (restart.attempt i).multiplier k omega,
        fun k ↦ (restart.attempt i).baseStep k omega)) ⁻¹'
        attemptFailureRecords (Ξ := Ξ) (m := m) K X =
      (restart.successEvent i)ᶜ := by
  -- Both sides are the negation of the public corrected completion criterion.
  ext omega
  simp only [Set.mem_preimage, attemptFailureRecords, Set.mem_compl_iff,
    Set.mem_setOf_eq]
  rw [restart.successEvent_eq_survivalEvent, mem_survivalEvent]
  simp only [Finset.mem_Icc, Set.mem_Icc]

/-- The corrected attempt-count tail is dominated
by the geometric failure probability. -/
theorem attemptCount_tail_le
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (confidence : ℝ)
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X) (initial_mem : x₀ ∈ X)
    (h_region : RegionCondition h oracle params confidence X) (t : ℕ) :
    ℙ {omega | (t : ℕ∞) < restart.attemptCount omega} ≤
      ENNReal.ofReal confidence ^ t := by
  -- Bound each corrected failure event by the common confidence level.
  have hfailure (i : ℕ) :
      ℙ (restart.successEvent i)ᶜ ≤ ENNReal.ofReal confidence := by
    have hsuccessNull : NullMeasurableSet (restart.successEvent i) ℙ := by
      rw [restart.successEvent_eq_survivalEvent]
      exact nullMeasurableSet_survivalEvent (restart.attempt i) X hX K
    have hsuccessLower : ENNReal.ofReal (1 - confidence) ≤
        ℙ (restart.successEvent i) := by
      rw [restart.successEvent_eq_survivalEvent]
      exact survivalProbability_ge K hK confidence confidence_pos X hX initial_mem
        (restart.attempt i) h_region
    have hconfidence : ENNReal.ofReal confidence ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal confidence_lt_one.le
    calc
      ℙ (restart.successEvent i)ᶜ = 1 - ℙ (restart.successEvent i) :=
        prob_compl_eq_one_sub₀ hsuccessNull
      _ ≤ 1 - ENNReal.ofReal (1 - confidence) :=
        tsub_le_tsub_left hsuccessLower 1
      _ = ENNReal.ofReal confidence := by
        rw [ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one,
          ENNReal.sub_sub_cancel ENNReal.one_ne_top hconfidence]
  -- Mutual independence factors the finite intersection of record failures.
  have hfactor := restart.independent_attempt.measure_inter_preimage_eq_mul
    (Finset.range t)
    (sets := fun _ ↦ attemptFailureRecords (Ξ := Ξ) (m := m) K X)
    (fun _ _ ↦ measurableSet_attemptFailureRecords K X hX)
  rw [attemptCount_tail_eq_iInter_compl restart t]
  calc
    ℙ (⋂ i ∈ Finset.range t, (restart.successEvent i)ᶜ) =
        ∏ i ∈ Finset.range t, ℙ (restart.successEvent i)ᶜ := by
      simpa only [attemptFailureRecords_preimage] using hfactor
    _ ≤ ∏ _i ∈ Finset.range t, ENNReal.ofReal confidence :=
      Finset.prod_le_prod' fun i _hi ↦ hfailure i
    _ = ENNReal.ofReal confidence ^ t := by simp

/-- Independent corrected safeguarded restarts
terminate almost surely. -/
theorem terminatesAE
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∀ᵐ omega ∂ℙ, restart.firstAccepted omega ≠ ⊤ := by
  -- Nontermination lies in every geometrically decaying attempt-count tail.
  rw [ae_iff]
  simp only [not_ne_iff]
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1)
    (ENNReal.ofReal_lt_one.mpr confidence_lt_one) ?_
  intro t
  calc
    ℙ {omega | restart.firstAccepted omega = ⊤} ≤
        ℙ {omega | (t : ℕ∞) < restart.attemptCount omega} := by
      apply measure_mono
      intro omega homega
      have hcount : restart.attemptCount omega = ⊤ :=
        (restart.attemptCount_eq_top_iff omega).2 homega
      simp only [Set.mem_setOf_eq, hcount, ENat.coe_lt_top]
    _ ≤ ENNReal.ofReal confidence ^ t :=
      restart.attemptCount_tail_le confidence confidence_pos confidence_lt_one
        hX initial_mem h_region t
    _ = (1 : ℝ≥0) * ENNReal.ofReal confidence ^ t := by simp

/-- The expected number of corrected restart
attempts is at most `1 / (1 - confidence)`. -/
theorem expectedAttemptCount_le
    {K : ℕ} {hK : 2 ≤ K} {X : Set (EuclideanSpace ℝ (Fin n))}
    (confidence : ℝ) (confidence_pos : 0 < confidence)
    (confidence_lt_one : confidence < 1) (hX : MeasurableSet X)
    (initial_mem : x₀ ∈ X)
    (restart : SafeguardedRestart h oracle ℙ x₀ multiplier₀ params K hK X)
    (h_region : RegionCondition h oracle params confidence X) :
    ∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (1 / (1 - confidence)) := by
  -- Sum the tail estimate and normalize the geometric series in `ENNReal`.
  calc
    (∫⁻ omega, (restart.attemptCount omega : ℝ≥0∞) ∂ℙ) ≤
        ∑' t : ℕ, ℙ {omega | (t : ℕ∞) < restart.attemptCount omega} :=
      MeasureTheory.lintegral_enat_le_tsum_measure_lt restart.attemptCount
    _ ≤ ∑' t : ℕ, ENNReal.ofReal confidence ^ t :=
      ENNReal.tsum_le_tsum fun t ↦
        restart.attemptCount_tail_le confidence confidence_pos confidence_lt_one
          hX initial_mem h_region t
    _ = (1 - ENNReal.ofReal confidence)⁻¹ := ENNReal.tsum_geometric _
    _ = ENNReal.ofReal (1 / (1 - confidence)) := by
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr confidence_lt_one),
        ENNReal.ofReal_one, ENNReal.ofReal_sub 1 confidence_pos.le,
        ENNReal.ofReal_one, one_div]

end SafeguardedRestart

end LALM.Correction

end
