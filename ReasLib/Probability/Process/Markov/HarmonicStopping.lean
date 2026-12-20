/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Harmonic
public import ReasLib.Probability.Kernel.MatrixAction
public import ReasLib.Probability.Process.FirstHit
public import ReasLib.Probability.Process.Markov.Realization
public import Mathlib.Probability.Process.HittingTime
import ReasLib.Probability.Kernel.Singleton
import ReasLib.Probability.Process.Markov.OneStep
import ReasLib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Support

/-!
# Harmonic functions at first entrance

A bounded function harmonic outside a set equals the expected value
of that function at first entrance when the chain starts outside
the set and entrance occurs almost surely. The module also proves a
maximum principle for transition matrices. If a harmonic function
attains its greatest value at the starting state on the set of states
reachable with positive probability before or at entrance, it is
constant on that reachable set.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

section GeneralKernel

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable {Ω : Type v} [MeasurableSpace Ω]

variable {κ : Kernel E E} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X]

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- Under `P x`, the realized chain starts at the deterministic state
`x` almost surely. -/
private lemma initialState_ae_eq_start
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X) (x : E) :
    ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x := by
  -- Proof comment: rewrite the time-`0` event through the pushed-forward law and use the
  -- realization axiom `(P x).map (X 0) = dirac x`.
  have hprob : (P x : Measure Ω) (X 0 ⁻¹' {x}) = 1 := by
    have hInit := congrArg (fun ν : Measure E ↦ ν ({x} : Set E)) (hReal.initial_eq x)
    simpa [Measure.map_apply (hReal.measurable_process 0) (measurableSet_singleton x)] using hInit
  have hmeas : MeasurableSet (X 0 ⁻¹' {x}) := by
    simpa using (hReal.measurable_process 0) (measurableSet_singleton x)
  exact (mem_ae_iff_prob_eq_one hmeas).2 hprob

omit [DiscreteMeasurableSpace E] [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- The realized chain is adapted to its own natural filtration. -/
private lemma adapted_processFiltration
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X) :
    Adapted (processFiltration X) X := by
  intro n
  rw [processFiltration_apply]
  exact Measurable.of_comap_le
    (le_inf (hReal.measurable_process n).comap_le (present_le_generatedFiltrationSpace X n))


/-- Bounded range makes every sampled value `f (X n)` integrable
under the realization measure `(P x : Measure Ω)`. -/
private lemma integrable_comp_process_of_boundedRange
    {f : E → ℝ} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hf_bdd : Bornology.IsBounded (Set.range f)) (x : E) :
    ∀ n, Integrable (fun ω ↦ f (X n ω)) (P x : Measure Ω) := by
  intro n
  obtain ⟨R, hR⟩ := hf_bdd.exists_norm_le
  -- Proof comment: bounded range gives a uniform deterministic `L¹` bound on the sampled
  -- process.
  refine Integrable.mono' (integrable_const R)
    ((Measurable.of_discrete.comp (hX_meas n)).aestronglyMeasurable) ?_
  filter_upwards with ω
  simpa using hR (f (X n ω)) ⟨X n ω, rfl⟩

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω] in
/-- If the realized trajectory starts outside `A`, then the first
entrance time searched from `0` agrees with the first entrance time searched from `1`. -/
private lemma hittingAfter_zero_eq_one_of_not_mem_initial
    {A : Set E} {ω : Ω} (h0 : X 0 ω ∉ A) :
    hittingAfter X A 0 ω = hittingAfter X A 1 ω := by
  -- Proof comment: monotonicity in the search start gives one inequality, and `h0` excludes a
  -- hit at time `0`, so the first hit from time `0` must in fact occur at some time `≥ 1`.
  refine le_antisymm (hittingAfter_apply_mono (u := X) (s := A) (ω := ω) (by simp)) ?_
  by_cases htop : hittingAfter X A 0 ω = ⊤
  · have hle : hittingAfter X A 0 ω ≤ hittingAfter X A 1 ω :=
        hittingAfter_apply_mono (u := X) (s := A) (ω := ω) (by simp)
    simp [htop]
  · lift hittingAfter X A 0 ω to ℕ using htop with n hn
    have hn_ne_top : hittingAfter X A 0 ω ≠ ⊤ := by
      rw [← hn]
      simp
    have hidx : (hittingAfter X A 0 ω).untopA = n := by
      rw [← hn, WithTop.untopA_eq_untop (by simp)]
      exact (WithTop.untop_eq_iff (by simp)).2 rfl
    have hmem : X n ω ∈ A := by
      simpa [hidx] using
        hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 0) (ω := ω) hn_ne_top
    have hn_pos : 1 ≤ n := by
      by_contra hn_pos
      have hn_zero : n = 0 := by omega
      exact h0 (hn_zero ▸ hmem)
    simpa [hn] using
      hittingAfter_le_of_mem (u := X) (s := A) (n := 1) (ω := ω) hn_pos hmem

omit [MeasurableSpace Ω] in
/-- Before the first entrance time `τ`, truncating at the deterministic
time `n` leaves the stopped value equal to the raw time-`n` slice. -/
private lemma stoppedValue_min_const_eq_time_on_preHit
    {β : Type*} {Y : ℕ → Ω → β} {τ : Ω → ℕ∞} (n : ℕ) :
    Set.EqOn
      (stoppedValue Y (fun ω ↦ min (τ ω) (n : ℕ∞)))
      (Y n)
      {ω | (n : ℕ∞) < τ ω} := by
  intro ω hω
  -- Proof comment: on `{n < τ}`, the minimum picks the deterministic time `n`.
  have hmin : min (τ ω) (n : ℕ∞) = (n : ℕ∞) := min_eq_right (le_of_lt hω)
  have hidx : (min (τ ω) (n : ℕ∞)).untopA = n := by
    rw [hmin]
    simp
  change Y (min (τ ω) (n : ℕ∞)).untopA ω = Y n ω
  simpa using congrArg (fun k ↦ Y k ω) hidx

omit [MeasurableSpace Ω] in
/-- If the entrance time `τ` is still strictly after `n`, then the
`n + 1` truncation has not stopped yet either, so the stopped value is the raw time-`n + 1`
slice. -/
private lemma stoppedValue_min_const_succ_eq_time_on_preHit
    {β : Type*} {Y : ℕ → Ω → β} {τ : Ω → ℕ∞} (n : ℕ) :
    Set.EqOn
      (stoppedValue Y (fun ω ↦ min (τ ω) (((n + 1 : ℕ) : ℕ∞))))
      (Y (n + 1))
      {ω | (n : ℕ∞) < τ ω} := by
  intro ω hω
  -- Proof comment: `n < τ` means either `τ = ⊤` or `τ = m` with `n < m`, so the
  -- next truncation still reads time `n + 1`.
  have hmin : min (τ ω) (((n + 1 : ℕ) : ℕ∞)) = (((n + 1 : ℕ) : ℕ∞)) := by
    refine min_eq_right ?_
    by_cases htop : τ ω = ⊤
    · simp [htop]
    · lift τ ω to ℕ using htop with m hm
      have hmgt_top : (n : ℕ∞) < m := by
        simpa [hm] using hω
      have hmgt : n < m := by
        exact_mod_cast hmgt_top
      exact_mod_cast Nat.succ_le_of_lt hmgt
  have hidx : (min (τ ω) (((n + 1 : ℕ) : ℕ∞))).untopA = n + 1 := by
    have hcast : (((n + 1 : ℕ) : ℕ∞)) = (n : ℕ∞) + 1 := by
      simp
    have hne : ¬ ((n : ℕ∞) + 1 = ⊤) := by
      exact (show ((n : ℕ∞) + 1) < ⊤ by simp).ne
    rw [hmin]
    rw [hcast]
    rw [WithTop.untopA_eq_untop hne]
    exact (WithTop.untop_eq_iff hne).2 rfl
  change Y (min (τ ω) (((n + 1 : ℕ) : ℕ∞))).untopA ω = Y (n + 1) ω
  simpa using congrArg (fun k ↦ Y k ω) hidx

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- Restricting to an event `s` and pushing forward by `X n`
preserves the outside-`A` support assumption. -/
private lemma restrictedCurrentLaw_ae_notMem
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X)
    {A : Set E} {μ : Measure Ω} (n : ℕ) {s : Set Ω} (hs : MeasurableSet s)
    (hs_out : ∀ ⦃ω : Ω⦄, ω ∈ s → X n ω ∉ A) :
    ∀ᵐ y ∂((μ.restrict s).map (X n)), y ∉ A := by
  have hX_meas : Measurable (X n) := by
    simpa using hReal.measurable_process n
  have hsupport : ∀ᵐ ω ∂(μ.restrict s), X n ω ∉ A := by
    -- Proof comment: after restricting to `s`, almost every sample path still lies in `s`.
    filter_upwards [ae_restrict_mem hs] with ω hω
    exact hs_out hω
  -- Proof comment: push the restricted a.e. support statement forward through the time-`n`
  -- coordinate map.
  rw [MeasureTheory.ae_map_iff hX_meas.aemeasurable
    (MeasurableSet.of_discrete : MeasurableSet {y : E | y ∉ A})]
  exact hsupport

/-- The restricted one-step future law is the kernel average of the
restricted current law. -/
private lemma kernelCompIntegral_eq_restrictedSuccIntegral
    [hMarkov : IsMarkovKernel κ] {u : E → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
    (x : E) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ∫ y, ∫ z, u z ∂κ y ∂((((P x : Measure Ω).restrict s).map (X n))) =
      ∫ ω in s, u (X (n + 1) ω) ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let ν : Measure E := ((μ.restrict s).map (X n))
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X := inferInstance
  have hle : processFiltration X n ≤ generatedFiltrationSpace X n := by
    rw [processFiltration_apply]
    exact inf_le_right
  have hs_generated : MeasurableSet[generatedFiltrationSpace X n] s := hle s hs
  have hlaw : ((μ.restrict s).map (X (n + 1))) = κ ∘ₘ ν := by
    refine restrictMap_succ_eq_kernelComp_of_oneStep κ P X hReal.measurable_process
      (fun y A hA k ↦ ?_) x n hs_generated
    simpa only [pow_one, Nat.one_add] using hReal.markov_property y (A := A) hA k 1
  have hnext_int : Integrable u (((μ.restrict s).map (X (n + 1)))) := by
    -- Proof comment: boundedness of `u` keeps the restricted next-step slice integrable.
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict s) (f := X (n + 1)) (g := u)
        (Measurable.of_discrete.aestronglyMeasurable)
        (hReal.measurable_process (n + 1)).aemeasurable).2 <|
        (integrable_comp_process_of_boundedRange
          (P := P) (X := X) hReal.measurable_process hu_bdd x (n + 1)).restrict
  have hnext_map :
      ∫ y, u y ∂(((μ.restrict s).map (X (n + 1)))) =
        ∫ ω in s, u (X (n + 1) ω) ∂μ := by
    rw [MeasureTheory.integral_map (hReal.measurable_process (n + 1)).aemeasurable
      hnext_int.aestronglyMeasurable]
  have hcomp_int : Integrable u (κ ∘ₘ ν) := by
    -- Proof comment: rewrite the restricted next-step law through the Markov kernel.
    exact hlaw ▸ hnext_int
  have hcomp_integral :
      ∫ y, u y ∂(((μ.restrict s).map (X (n + 1)))) =
        ∫ y, ∫ z, u z ∂κ y ∂ν := by
    rw [hlaw]
    calc
      ∫ y, u y ∂(κ ∘ₘ ν)
          =
            ∫ y, u y ∂(
              (κ ∘ₖ ProbabilityTheory.Kernel.const Unit ν) ()) := by
              rw [ProbabilityTheory.Kernel.comp_const, ProbabilityTheory.Kernel.const_apply]
      _ = ∫ y, ∫ z, u z ∂κ y ∂ν := by
            exact
              ProbabilityTheory.Kernel.integral_comp
                (η := κ) (κ := ProbabilityTheory.Kernel.const Unit ν)
                (a := ()) <| by
                  rw [ProbabilityTheory.Kernel.comp_const, ProbabilityTheory.Kernel.const_apply]
                  exact hcomp_int
  -- Proof comment: first transport to the one-step kernel average, then read the restricted
  -- next-step slice as an integral against the pushed-forward law.
  calc
    ∫ y, ∫ z, u z ∂κ y ∂ν
        = ∫ y, u y ∂(((μ.restrict s).map (X (n + 1)))) := hcomp_integral.symm
    _ = ∫ ω in s, u (X (n + 1) ω) ∂μ := hnext_map

omit [DiscreteMeasurableSpace E] in
/-- If a measure is supported outside `A`, then harmonicity outside
`A` collapses the one-step kernel average back to the current integral. -/
private lemma harmonicOutsideKernelAverage_eq_currentIntegral
    {A : Set E} {u : E → ℝ}
    (hu_harmonic : IsHarmonicOutside κ A u) {ν : Measure E}
    (hν_out : ∀ᵐ y ∂ν, y ∉ A) :
    ∫ y, ∫ z, u z ∂κ y ∂ν = ∫ y, u y ∂ν := by
  -- Proof comment: harmonicity gives the pointwise identity `Ku = u` on the support of `ν`.
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hν_out] with y hy
  exact (hu_harmonic hy).2.symm

/-- On a time-`n` history event where the current state stays outside
`A`, harmonicity outside `A` identifies the time-`n` and time-`n + 1` set integrals. -/
private lemma harmonicOutsideSetIntegralSuccEqOnEvent
    {A : Set E} {u : E → ℝ} (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_harmonic : IsHarmonicOutside κ A u) (x : E)
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s)
    (hs_out : ∀ ⦃ω : Ω⦄, ω ∈ s → X n ω ∉ A) :
    ∫ ω in s, u (X n ω) ∂(P x : Measure Ω) =
      ∫ ω in s, u (X (n + 1) ω) ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let ν : Measure E := ((μ.restrict s).map (X n))
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X := inferInstance
  have hcurrent_int : Integrable u ν := by
    -- Proof comment: boundedness of `u` makes the restricted current-state law integrable.
    exact
      (MeasureTheory.integrable_map_measure
        (μ := μ.restrict s) (f := X n) (g := u)
        (Measurable.of_discrete.aestronglyMeasurable)
        (hReal.measurable_process n).aemeasurable).2 <|
        (integrable_comp_process_of_boundedRange
          (P := P) (X := X) hReal.measurable_process hu_bdd x n).restrict
  have hcurrent_map :
      ∫ y, u y ∂ν = ∫ ω in s, u (X n ω) ∂μ := by
    change ∫ y, u y ∂((μ.restrict s).map (X n)) = ∫ ω, u (X n ω) ∂(μ.restrict s)
    rw [MeasureTheory.integral_map (hReal.measurable_process n).aemeasurable
      hcurrent_int.aestronglyMeasurable]
  have hν_out : ∀ᵐ y ∂ν, y ∉ A := by
    simpa [ν] using
      restrictedCurrentLaw_ae_notMem
        (P := P) (X := X) (κ := κ) (hReal := hReal) (A := A)
        (μ := μ) n ((processFiltration X).le n s hs) hs_out
  have hMarkov : IsMarkovKernel κ := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  calc
    ∫ ω in s, u (X n ω) ∂μ = ∫ y, u y ∂ν := hcurrent_map.symm
    _ = ∫ y, ∫ z, u z ∂κ y ∂ν := by
          exact
            (harmonicOutsideKernelAverage_eq_currentIntegral
              (A := A) (u := u) hu_harmonic hν_out).symm
    _ = ∫ ω in s, u (X (n + 1) ω) ∂μ := by
          simpa [ν, μ] using
            kernelCompIntegral_eq_restrictedSuccIntegral
              (P := P) (X := X) (κ := κ) (hMarkov := hMarkov) hu_bdd x n hs

/-- `hittingAfter X A 0` is the entrance time used in the stopped
potential formulas. -/
private abbrev firstEntranceTimeFromZero (A : Set E) : Ω → ℕ∞ :=
  hittingAfter X A 0

/-- `potentialAlongTrajectory u n ω = u (X n ω)` records the
potential along the realized chain. -/
private abbrev potentialAlongTrajectory (u : E → ℝ) : ℕ → Ω → ℝ :=
  fun n ω ↦ u (X n ω)

/-- The deterministic truncation of the stopped potential at time
`n` is `u (X_{τ₀ ∧ n})`. -/
private abbrev truncatedStoppedPotential (A : Set E) (u : E → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦
    stoppedValue (potentialAlongTrajectory (X := X) u)
      (fun ω' ↦ min (firstEntranceTimeFromZero (X := X) A ω') (n : ℕ∞)) ω

/-- The fully stopped potential is `u (X_{τ₀})`. -/
private abbrev stoppedPotentialAtFirstEntrance (A : Set E) (u : E → ℝ) : Ω → ℝ :=
  fun ω ↦
    stoppedValue (potentialAlongTrajectory (X := X) u)
      (firstEntranceTimeFromZero (X := X) A) ω

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] [MeasurableSpace Ω] in
/-- The deterministic truncation `u (X_{τ₀ ∧ n})` is exactly the
stopped process associated with `u ∘ X` and the entrance time `τ₀`. -/
private lemma truncatedStoppedPotential_eq_stoppedProcess
    {A : Set E} {u : E → ℝ} :
    truncatedStoppedPotential (X := X) A u =
      MeasureTheory.stoppedProcess
        (potentialAlongTrajectory (X := X) u)
        (firstEntranceTimeFromZero (X := X) A) := by
  -- Proof comment: both sides evaluate `u` at the same truncated index; only the spelling of
  -- the minimum differs.
  ext n ω
  change
    stoppedValue (potentialAlongTrajectory (X := X) u)
      (fun ω' ↦ min (firstEntranceTimeFromZero (X := X) A ω') (n : ℕ∞)) ω
      =
    u (X (min (n : ℕ∞) (firstEntranceTimeFromZero (X := X) A ω)).untopA ω)
  rw [min_comm]
  rfl

/-- On any time-`n` history event, one deterministic truncation step
of the stopped potential keeps the same restricted expectation. -/
private lemma truncatedStoppedPotential_setIntegral_succEqOnHistory
    {A : Set E} {u : E → ℝ} {x : E}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_harmonic : IsHarmonicOutside κ A u)
    (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ∫ ω in s, truncatedStoppedPotential (X := X) A u (n + 1) ω ∂(P x : Measure Ω)
      =
      ∫ ω in s, truncatedStoppedPotential (X := X) A u n ω ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let τ₀ : Ω → ℕ∞ := firstEntranceTimeFromZero (X := X) A
  let Y : ℕ → Ω → ℝ := potentialAlongTrajectory (X := X) u
  let F : ℕ → Ω → ℝ := truncatedStoppedPotential (X := X) A u
  let post : Set Ω := {ω | τ₀ ω ≤ n}
  let pre : Set Ω := {ω | (n : ℕ∞) < τ₀ ω}
  let postS : Set Ω := s ∩ post
  let preS : Set Ω := s ∩ pre
  have hτ0_stop : IsStoppingTime (processFiltration X) τ₀ := by
    -- Proof comment: `τ₀` is exactly the first entrance time searched from `0`.
    exact Adapted.isStoppingTime_hittingAfter (n := 0)
      (adapted_processFiltration (κ := κ) (P := P) (X := X) inferInstance)
      MeasurableSet.of_discrete
  have hpost_meas : MeasurableSet post := by
    -- Proof comment: the post-hit slice is measurable because `τ₀` is a stopping time.
    exact hτ0_stop.measurableSpace_le _ (hτ0_stop.measurableSet_le' n)
  have hpre_fil : MeasurableSet[processFiltration X n] pre := by
    -- Proof comment: the pre-hit slice is the standard `{n < τ₀}` stopping-time event.
    exact hτ0_stop.measurableSet_gt n
  have hpostS_meas : MeasurableSet postS := ((processFiltration X).le n s hs).inter hpost_meas
  have hpreS_fil : MeasurableSet[processFiltration X n] preS := hs.inter hpre_fil
  have hpreS_meas : MeasurableSet preS := (processFiltration X).le n preS hpreS_fil
  have hpartition : postS ∪ preS = s := by
    ext ω
    by_cases hω : τ₀ ω ≤ n
    · simp [postS, preS, post, pre, hω]
    · have hlt : (n : ℕ∞) < τ₀ ω := lt_of_not_ge hω
      simp [postS, preS, post, pre, hω, hlt]
  have hdisj : Disjoint postS preS := by
    refine Set.disjoint_left.2 ?_
    intro ω hωpost hωpre
    have hpostω : τ₀ ω ≤ n := by
      simpa [postS, post] using hωpost.2
    have hpreω : (n : ℕ∞) < τ₀ ω := by
      simpa [preS, pre] using hωpre.2
    exact (not_lt_of_ge hpostω) hpreω
  have hY_int : ∀ k, Integrable (Y k) μ := by
    intro k
    simpa [Y, μ] using
      integrable_comp_process_of_boundedRange
        (P := P) (X := X)
        ((inferInstance : IsMarkovProcessRealization
          (fun n : ℕ ↦ κ ^ n) P X).measurable_process)
        hu_bdd x k
  have hF_int : ∀ k, Integrable (F k) μ := by
    intro k
    -- Proof comment: each truncation samples the bounded potential process at the bounded
    -- stopping time `τ₀ ∧ k`.
    exact
      integrable_stoppedValue ℕ (hτ0_stop.min_const k) hY_int (fun ω ↦ min_le_right _ _)
  have hpost_eq_succ :
      Set.EqOn (F (n + 1)) (stoppedValue Y τ₀) postS := by
    intro ω hω
    have hpostω : τ₀ ω ≤ n := by
      simpa [postS, post] using hω.2
    -- Proof comment: once `τ₀` has occurred by time `n`, enlarging the deterministic cutoff
    -- still leaves the stopped value frozen at `τ₀`.
    exact
      (stoppedValue_min_const_eqOn_le_const (X := Y) (σ := τ₀) (n := n + 1))
        (show τ₀ ω ≤ n + 1 from le_trans hpostω (by simp))
  have hpost_eq_curr :
      Set.EqOn (F n) (stoppedValue Y τ₀) postS := by
    intro ω hω
    -- Proof comment: on the same post-hit slice, the time-`n` truncation has already stopped.
    exact
      (stoppedValue_min_const_eqOn_le_const (X := Y) (σ := τ₀) (n := n))
        (by simpa [postS, post] using hω.2)
  have hpost_eq :
      ∫ ω in postS, F (n + 1) ω ∂μ = ∫ ω in postS, F n ω ∂μ := by
    calc
      ∫ ω in postS, F (n + 1) ω ∂μ = ∫ ω in postS, stoppedValue Y τ₀ ω ∂μ := by
        exact MeasureTheory.setIntegral_congr_fun hpostS_meas hpost_eq_succ
      _ = ∫ ω in postS, F n ω ∂μ := by
        exact MeasureTheory.setIntegral_congr_fun hpostS_meas hpost_eq_curr.symm
  have hpre_eq_succ :
      Set.EqOn (F (n + 1)) (Y (n + 1)) preS := by
    intro ω hω
    -- Proof comment: before the hit time, the `n + 1` truncation has not yet stopped.
    exact
      (stoppedValue_min_const_succ_eq_time_on_preHit (Y := Y) (τ := τ₀) n)
        (by simpa [preS, pre] using hω.2)
  have hpre_eq_curr :
      Set.EqOn (F n) (Y n) preS := by
    intro ω hω
    -- Proof comment: the time-`n` truncation likewise reads the raw time-`n` slice on `preS`.
    exact
      (stoppedValue_min_const_eq_time_on_preHit (Y := Y) (τ := τ₀) n)
        (by simpa [preS, pre] using hω.2)
  have hs_out : ∀ ⦃ω : Ω⦄, ω ∈ preS → X n ω ∉ A := by
    intro ω hω
    -- Proof comment: if `X n ω` were already in `A`, then the first entrance time could not
    -- lie strictly after `n`.
    exact
      notMem_of_lt_hittingAfter
        (u := X) (s := A) (n := 0) (ω := ω) (k := n)
        hω.2 (by simp)
  have hharmonic :
      ∫ ω in preS, Y n ω ∂μ = ∫ ω in preS, Y (n + 1) ω ∂μ := by
    simpa [Y] using
      harmonicOutsideSetIntegralSuccEqOnEvent
        (P := P) (X := X) (κ := κ) (A := A) (u := u)
        hu_bdd hu_harmonic x n hpreS_fil hs_out
  have hpre_eq :
      ∫ ω in preS, F (n + 1) ω ∂μ = ∫ ω in preS, F n ω ∂μ := by
    calc
      ∫ ω in preS, F (n + 1) ω ∂μ = ∫ ω in preS, Y (n + 1) ω ∂μ := by
        exact MeasureTheory.setIntegral_congr_fun hpreS_meas hpre_eq_succ
      _ = ∫ ω in preS, Y n ω ∂μ := hharmonic.symm
      _ = ∫ ω in preS, F n ω ∂μ := by
        exact MeasureTheory.setIntegral_congr_fun hpreS_meas hpre_eq_curr.symm
  have hsplit_succ :
      ∫ ω in s, F (n + 1) ω ∂μ =
        ∫ ω in postS, F (n + 1) ω ∂μ + ∫ ω in preS, F (n + 1) ω ∂μ := by
    simpa [hpartition] using
      (MeasureTheory.setIntegral_union
        hdisj hpreS_meas (hF_int (n + 1)).restrict (hF_int (n + 1)).restrict)
  have hsplit_curr :
      ∫ ω in s, F n ω ∂μ = ∫ ω in postS, F n ω ∂μ + ∫ ω in preS, F n ω ∂μ := by
    simpa [hpartition] using
      (MeasureTheory.setIntegral_union
        hdisj hpreS_meas (hF_int n).restrict (hF_int n).restrict)
  -- Proof comment: split the history event into the post-hit and pre-hit pieces, then use the
  -- frozen-value identity on the former and harmonicity on the latter.
  calc
    ∫ ω in s, F (n + 1) ω ∂μ
        = ∫ ω in postS, F (n + 1) ω ∂μ + ∫ ω in preS, F (n + 1) ω ∂μ := hsplit_succ
    _ = ∫ ω in postS, F n ω ∂μ + ∫ ω in preS, F (n + 1) ω ∂μ := by rw [hpost_eq]
    _ = ∫ ω in postS, F n ω ∂μ + ∫ ω in preS, F n ω ∂μ := by rw [hpre_eq]
    _ = ∫ ω in s, F n ω ∂μ := hsplit_curr.symm

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- The truncated stopped-potential process is strongly adapted to
the natural filtration of the realized chain. -/
private lemma truncatedStoppedPotential_stronglyAdapted
    {A : Set E} {u : E → ℝ}
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X) :
    StronglyAdapted (processFiltration X) (truncatedStoppedPotential (X := X) A u) := by
  let Y : ℕ → Ω → ℝ := potentialAlongTrajectory (X := X) u
  let τ₀ : Ω → ℕ∞ := firstEntranceTimeFromZero (X := X) A
  have hX_adapted : Adapted (processFiltration X) X :=
    adapted_processFiltration (P := P) (X := X) hReal
  have hY_strong : StronglyAdapted (processFiltration X) Y := by
    intro n
    -- Proof comment: the time-`n` state is measurable with respect to its own history, and the
    -- discrete target makes `u ∘ X_n` strongly measurable.
    exact (Measurable.of_discrete.comp (hX_adapted n)).stronglyMeasurable
  have hτ0_stop : IsStoppingTime (processFiltration X) τ₀ := by
    -- Proof comment: the entrance time used in the truncation is a stopping time.
    exact (adapted_processFiltration (P := P) (X := X)
      (κ := κ) hReal).isStoppingTime_hittingAfter
        (n := 0) MeasurableSet.of_discrete
  -- Proof comment: after identifying the truncations with the stopped process, the owner
  -- stopped-process adaptedness theorem applies directly.
  rw [truncatedStoppedPotential_eq_stoppedProcess (X := X) (A := A) (u := u)]
  exact StronglyAdapted.stoppedProcess_of_discrete hY_strong hτ0_stop

/-- The bounded stopped potential process
`F n ω = u (X_{τ₀ ∧ n}(ω))` is a martingale. -/
private lemma truncatedStoppedPotential_martingale
    {A : Set E} {u : E → ℝ} {x : E}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_harmonic : IsHarmonicOutside κ A u) :
    Martingale (truncatedStoppedPotential (X := X) A u) (processFiltration X)
      (P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let τ₀ : Ω → ℕ∞ := firstEntranceTimeFromZero (X := X) A
  let Y : ℕ → Ω → ℝ := potentialAlongTrajectory (X := X) u
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X := inferInstance
  have hτ0_stop : IsStoppingTime (processFiltration X) τ₀ := by
    -- Proof comment: this is the same first-entrance stopping time used in the truncation.
    exact (adapted_processFiltration (P := P) (X := X)
      (κ := κ) hReal).isStoppingTime_hittingAfter
        (n := 0) MeasurableSet.of_discrete
  have hY_int : ∀ n, Integrable (Y n) μ := by
    intro n
    simpa [Y, μ] using
      integrable_comp_process_of_boundedRange
        (P := P) (X := X) hReal.measurable_process
        hu_bdd x n
  have hF_int :
      ∀ n, Integrable (truncatedStoppedPotential (X := X) A u n) μ := by
    intro n
    -- Proof comment: identify the truncation with the stopped process and use the owner
    -- integrability theorem for stopped processes.
    rw [truncatedStoppedPotential_eq_stoppedProcess (X := X) (A := A) (u := u)]
    simpa [Y, τ₀] using
      integrable_stoppedProcess (μ := μ) (ℱ := processFiltration X) (u := Y) (τ := τ₀)
        hτ0_stop hY_int n
  -- Proof comment: the history-event equality proved above is exactly the set-integral
  -- criterion used by the martingale constructor.
  exact
    MeasureTheory.martingale_of_setIntegral_eq_succ
      (truncatedStoppedPotential_stronglyAdapted
        (P := P) (X := X) (A := A) (u := u) hReal)
      hF_int
      (fun n s hs ↦
        (truncatedStoppedPotential_setIntegral_succEqOnHistory
          (P := P) (X := X) (κ := κ) (A := A) (u := u) (x := x)
          hu_bdd hu_harmonic n hs).symm)

/-- The martingale optional-sampling theorem at deterministic times
shows that every truncation still has expectation `u x`. -/
private lemma truncatedStoppedPotential_expectation_eq_start
    {A : Set E} {u : E → ℝ} {x : E}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_harmonic : IsHarmonicOutside κ A u)
    (hstart : ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x) :
    ∀ n,
      ∫ ω, truncatedStoppedPotential (X := X) A u n ω ∂(P x : Measure Ω) = u x := by
  let μ : Measure Ω := (P x : Measure Ω)
  let F : ℕ → Ω → ℝ := truncatedStoppedPotential (X := X) A u
  have hF0_ae : (fun ω ↦ F 0 ω) =ᵐ[μ] fun _ ↦ u x := by
    -- Proof comment: the time-`0` truncation reads the initial state, which is almost surely
    -- equal to `x`.
    filter_upwards [hstart] with ω hω
    calc
      F 0 ω
          = u (X ((min (firstEntranceTimeFromZero (X := X) A ω) (0 : ℕ∞)).untopA) ω) := by
              rfl
      _ = u (X 0 ω) := by
        have hzero :
            (min (firstEntranceTimeFromZero (X := X) A ω) (0 : ℕ∞)).untopA = 0 := by
          rw [min_eq_right (by simp)]
          rw [WithTop.untopA_eq_untop (show ((0 : ℕ∞) ≠ ⊤) by simp)]
          exact (WithTop.untop_eq_iff (show ((0 : ℕ∞) ≠ ⊤) by simp)).2 rfl
        rw [hzero]
      _ = u x := by simp [hω]
  have hF0_eq : ∫ ω, F 0 ω ∂μ = u x := by
    calc
      ∫ ω, F 0 ω ∂μ = ∫ ω, u x ∂μ := by exact integral_congr_ae hF0_ae
      _ = u x := by simp [μ]
  have hFmgle : Martingale F (processFiltration X) μ := by
    simpa [F, μ] using
      truncatedStoppedPotential_martingale
        (P := P) (X := X) (κ := κ) (A := A) (u := u) (x := x)
        hu_bdd hu_harmonic
  intro n
  have hconst :
      ∫ ω, F n ω ∂μ = ∫ ω, F 0 ω ∂μ := by
    -- Proof comment: apply bounded optional stopping to the martingale `F` between the constant
    -- times `0` and `n`.
    simpa only [stoppedValue_const] using
      (martingale_expected_stoppedValue_eq_of_le_of_bounded
        (X := F) (μ := μ) (ℱ := processFiltration X) hFmgle
        (isStoppingTime_const (processFiltration X) 0)
        (isStoppingTime_const (processFiltration X) n)
        (fun _ ↦ show (0 : ℕ∞) ≤ (n : ℕ∞) by simp)
        (N := n) (fun _ ↦ le_rfl))
  calc
    ∫ ω, F n ω ∂μ = ∫ ω, F 0 ω ∂μ := hconst
    _ = u x := hF0_eq

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- If `τ₀` is almost surely finite, then the bounded truncations of
`u (X_{τ₀ ∧ n})` converge almost surely to the full stopped value `u (X_{τ₀})`. -/
private lemma truncatedStoppedPotential_ae_tendsto
    {A : Set E} {u : E → ℝ} {x : E}
    (hτ0_ae_ne_top : ∀ᵐ ω ∂(P x : Measure Ω), hittingAfter X A 0 ω ≠ ⊤) :
    ∀ᵐ ω ∂(P x : Measure Ω),
      Filter.Tendsto
        (fun n ↦ truncatedStoppedPotential (X := X) A u n ω)
        Filter.atTop
        (nhds (stoppedPotentialAtFirstEntrance (X := X) A u ω)) := by
  let μ : Measure Ω := (P x : Measure Ω)
  have hτ0_ae_ne_top' :
      ∀ᵐ ω ∂μ, firstEntranceTimeFromZero (X := X) A ω ≠ ⊤ := by
    exact hτ0_ae_ne_top
  -- Proof comment: on almost every path, once `n` passes the finite entrance time, every
  -- truncation has already stabilized at the terminal stopped value.
  filter_upwards
    [stoppedValue_truncation_ae_eventuallyEq
      (X := potentialAlongTrajectory (X := X) u) (μ := μ)
      (τ := firstEntranceTimeFromZero (X := X) A) hτ0_ae_ne_top'] with
    ω hω
  have hEq :
      (fun n ↦ truncatedStoppedPotential (X := X) A u n ω) =ᶠ[Filter.atTop]
        fun _ ↦ stoppedPotentialAtFirstEntrance (X := X) A u ω := by
    filter_upwards [hω] with n hn
    simpa [truncatedStoppedPotential, stoppedPotentialAtFirstEntrance] using hn
  exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- Boundedness of `u` supplies a uniform deterministic norm bound
for all truncated stopped values `u (X_{τ₀ ∧ n})`. -/
private lemma truncatedStoppedPotential_norm_bound
    {A : Set E} {u : E → ℝ} {x : E}
    (hu_bdd : Bornology.IsBounded (Set.range u)) :
    ∃ R, ∀ n, ∀ᵐ ω ∂(P x : Measure Ω), ‖truncatedStoppedPotential (X := X) A u n ω‖ ≤ R := by
  obtain ⟨R, hR⟩ := Bornology.IsBounded.exists_norm_le (s := Set.range u) hu_bdd
  refine ⟨R, ?_⟩
  intro n
  -- Proof comment: every truncation still evaluates `u` at some realized state of the chain.
  filter_upwards with ω
  change ‖u (X (min (firstEntranceTimeFromZero (X := X) A ω) (n : ℕ∞)).untopA ω)‖ ≤ R
  exact hR _ ⟨X (min (firstEntranceTimeFromZero (X := X) A ω) (n : ℕ∞)).untopA ω, rfl⟩

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- Dominated convergence upgrades the truncated stopped-value
expectations to the full stopped value at `τ₀`. -/
private lemma truncatedStoppedPotentialIntegral_eq_stoppedValue
    {A : Set E} {u : E → ℝ} {x : E}
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hτ0_ae_ne_top : ∀ᵐ ω ∂(P x : Measure Ω), hittingAfter X A 0 ω ≠ ⊤)
    (htrunc :
      ∀ n,
        ∫ ω, truncatedStoppedPotential (X := X) A u n ω ∂(P x : Measure Ω) = u x) :
    ∫ ω, stoppedPotentialAtFirstEntrance (X := X) A u ω ∂(P x : Measure Ω) = u x := by
  let μ : Measure Ω := (P x : Measure Ω)
  let τ₀ : Ω → ℕ∞ := firstEntranceTimeFromZero (X := X) A
  let Y : ℕ → Ω → ℝ := potentialAlongTrajectory (X := X) u
  let F : ℕ → Ω → ℝ := truncatedStoppedPotential (X := X) A u
  have hτ0_stop : IsStoppingTime (processFiltration X) τ₀ := by
    -- Proof comment: the truncated stopped values use the same entrance time `τ₀`.
    exact (adapted_processFiltration (P := P) (X := X)
      (κ := κ) hReal).isStoppingTime_hittingAfter
        (n := 0) MeasurableSet.of_discrete
  have hY_int : ∀ n, Integrable (Y n) μ := by
    intro n
    simpa [Y, μ, potentialAlongTrajectory] using
      integrable_comp_process_of_boundedRange
        (P := P) (X := X) hReal.measurable_process
        hu_bdd x n
  have hF_int : ∀ n, Integrable (F n) μ := by
    intro n
    exact
      integrable_stoppedValue ℕ (hτ0_stop.min_const n) hY_int (fun ω ↦ min_le_right _ _)
  have hF_integral_eq : ∀ n, ∫ ω, F n ω ∂μ = u x := by
    simpa [F] using htrunc
  have hF_tendsto :
      ∀ᵐ ω ∂μ,
        Filter.Tendsto (fun n ↦ F n ω) Filter.atTop (nhds (stoppedValue Y τ₀ ω)) := by
    simpa [F, Y, τ₀, truncatedStoppedPotential, stoppedPotentialAtFirstEntrance,
      potentialAlongTrajectory, firstEntranceTimeFromZero] using
      truncatedStoppedPotential_ae_tendsto
        (P := P) (X := X) (A := A) (u := u) (x := x) hτ0_ae_ne_top
  obtain ⟨R, hF_norm_bound⟩ :=
    truncatedStoppedPotential_norm_bound
      (P := P) (X := X) (A := A) (u := u) (x := x) hu_bdd
  have hF_integral_tendsto :
      Filter.Tendsto (fun n ↦ ∫ ω, F n ω ∂μ) Filter.atTop
        (nhds (∫ ω, stoppedValue Y τ₀ ω ∂μ)) := by
    -- Proof comment: after separating almost-sure convergence from uniform domination, the
    -- limit of the expectations is a direct dominated-convergence consequence.
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ R)
      (fun n ↦ (hF_int n).aestronglyMeasurable)
      (integrable_const R)
      hF_norm_bound hF_tendsto
  have hconst_tendsto :
      Filter.Tendsto (fun n ↦ ∫ ω, F n ω ∂μ) Filter.atTop (nhds (u x)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    exact Filter.Eventually.of_forall fun n ↦ (hF_integral_eq n).symm
  exact tendsto_nhds_unique hF_integral_tendsto hconst_tendsto

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- The event that the first entrance time searched from `1` is
finite is measurable. -/
private lemma measurableSet_hittingAfter_one_lt_top
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X)
    (A : Set E) :
    MeasurableSet {ω | hittingAfter X A 1 ω < ⊤} := by
  have hEq : {ω | hittingAfter X A 1 ω < ⊤} = ⋃ n : ℕ, X n.succ ⁻¹' A := by
    ext ω
    constructor
    · intro hω
      have hne_top : hittingAfter X A 1 ω ≠ ⊤ := lt_top_iff_ne_top.mp hω
      lift hittingAfter X A 1 ω to ℕ using hne_top with m hm
      have hm_ne_top : hittingAfter X A 1 ω ≠ ⊤ := by
        rw [← hm]
        simp
      have hm_idx : (hittingAfter X A 1 ω).untopA = m := by
        rw [← hm, WithTop.untopA_eq_untop (by simp)]
        exact (WithTop.untop_eq_iff (by simp)).2 rfl
      have hm_mem : X m ω ∈ A := by
        -- Proof comment: a finite first entrance time always lands inside the target set.
        simpa [hm_idx] using
          hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 1) (ω := ω) hm_ne_top
      have hm_ne_zero : m ≠ 0 := by
        intro hm_zero
        have hm_pos_top : (1 : ℕ∞) ≤ hittingAfter X A 1 ω :=
          le_hittingAfter (u := X) (s := A) (n := 1) ω
        have hm_zero_top : hittingAfter X A 1 ω = 0 := by
          symm
          simpa [hm_zero] using hm
        have hm_absurd : (1 : ℕ∞) ≤ (0 : ℕ∞) := by
          exact hm_zero_top ▸ hm_pos_top
        have hnot : ¬ ((1 : ℕ∞) ≤ (0 : ℕ∞)) := by simp
        exact hnot hm_absurd
      rcases Nat.exists_eq_succ_of_ne_zero hm_ne_zero with ⟨n, rfl⟩
      exact Set.mem_iUnion.2 ⟨n, by simpa [Set.mem_preimage] using hm_mem⟩
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      have hn_mem : X n.succ ω ∈ A := by
        simpa [Set.mem_preimage] using hn
      have hle :
          hittingAfter X A 1 ω ≤ n.succ := by
        exact
          hittingAfter_le_of_mem (u := X) (s := A) (n := 1) (ω := ω)
            (Nat.succ_le_succ (Nat.zero_le n)) hn_mem
      exact lt_of_le_of_lt hle (by simp)
  rw [hEq]
  refine MeasurableSet.iUnion ?_
  intro n
  exact (hReal.measurable_process n.succ) MeasurableSet.of_discrete

omit [IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X] in
/-- The probability-one finiteness assumption on `hittingAfter X A 1`
upgrades to an almost-sure statement. -/
private lemma hittingAfter_one_ae_ne_top_of_prob_eq_one
    {A : Set E} {x : E}
    (hReal : IsMarkovProcessRealization (fun n : ℕ ↦ κ ^ n) P X)
    (hτ : (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1) :
    ∀ᵐ ω ∂(P x : Measure Ω), hittingAfter X A 1 ω ≠ ⊤ := by
  have hτ_ae : ∀ᵐ ω ∂(P x : Measure Ω), hittingAfter X A 1 ω < ⊤ :=
    (mem_ae_iff_prob_eq_one
      (measurableSet_hittingAfter_one_lt_top (P := P) (X := X) (κ := κ) hReal A)).2 hτ
  simpa [lt_top_iff_ne_top] using hτ_ae

/-- If the chain starts outside `A` almost surely, then the
first-entrance times searched from `0` and from `1` agree almost surely. -/
private lemma firstEntranceTimeFromZero_ae_eq_hittingAfter_one
    {A : Set E} {x : E}
    (hx : x ∉ A)
    (hstart : ∀ᵐ ω ∂(P x : Measure Ω), X 0 ω = x) :
    ∀ᵐ ω ∂(P x : Measure Ω),
      firstEntranceTimeFromZero (X := X) A ω = hittingAfter X A 1 ω := by
  -- Proof comment: once `X 0 = x ∉ A`, the search from `0` cannot stop at time `0`.
  filter_upwards [hstart] with ω hω
  have hx0 : X 0 ω ∉ A := by
    simpa [hω] using hx
  exact
    hittingAfter_zero_eq_one_of_not_mem_initial (X := X) (A := A) hx0

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- Almost-sure finiteness of `hittingAfter X A 1` transfers to the
proof-local stopping time `hittingAfter X A 0`. -/
private lemma firstEntranceTimeFromZero_ae_ne_top
    {A : Set E} {x : E}
    (hτ01_ae :
      ∀ᵐ ω ∂(P x : Measure Ω),
        firstEntranceTimeFromZero (X := X) A ω = hittingAfter X A 1 ω)
    (hτ1_ae_ne_top :
      ∀ᵐ ω ∂(P x : Measure Ω), hittingAfter X A 1 ω ≠ ⊤) :
    ∀ᵐ ω ∂(P x : Measure Ω), firstEntranceTimeFromZero (X := X) A ω ≠ ⊤ := by
  -- Proof comment: rewrite the local stopping time through the almost-sure equality with the
  -- textbook entrance time.
  filter_upwards [hτ01_ae, hτ1_ae_ne_top] with ω hω hfin
  rw [hω]
  exact hfin

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- Stopping the potential process `u ∘ X` is pointwise the same as
applying `u` to the stopped chain. -/
private lemma stoppedPotentialAtFirstEntrance_ae_eq_u_stoppedValue
    {A : Set E} {u : E → ℝ} {x : E} :
    (fun ω ↦ stoppedPotentialAtFirstEntrance (X := X) A u ω) =ᵐ[(P x : Measure Ω)]
      fun ω ↦ u (stoppedValue X (firstEntranceTimeFromZero (X := X) A) ω) := by
  -- Proof comment: this is a direct normalization of the two spellings of the stopped value.
  filter_upwards with ω
  simp [stoppedPotentialAtFirstEntrance, potentialAlongTrajectory, firstEntranceTimeFromZero,
    stoppedValue]

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- After transporting the stopping time from `0` to `1`, applying
`u` to the stopped chain is unchanged almost surely. -/
private lemma u_stoppedValue_firstEntrance_transport_ae
    {A : Set E} {u : E → ℝ} {x : E}
    (hτ01_ae :
      ∀ᵐ ω ∂(P x : Measure Ω),
        firstEntranceTimeFromZero (X := X) A ω = hittingAfter X A 1 ω) :
    (fun ω ↦ u (stoppedValue X (firstEntranceTimeFromZero (X := X) A) ω)) =ᵐ[(P x : Measure Ω)]
      fun ω ↦ u (stoppedValue X (hittingAfter X A 1) ω) := by
  -- Proof comment: replace the proof-local stopping time by the textbook one on the almost-sure
  -- set where they coincide.
  filter_upwards [hτ01_ae] with ω hω
  simp [stoppedValue, hω]

include κ in
/-- For a realization of the powers of `κ`, a bounded real-valued function harmonic outside
`A` equals its expected value at first entrance into `A` from a starting state outside `A`,
provided the entrance time searched from time `1` is almost surely finite. -/
public theorem harmonic_eq_expectation_at_firstEntrance
    {A : Set E} {u : E → ℝ} {x : E}
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hu_harmonic : IsHarmonicOutside κ A u)
    (hx : x ∉ A)
    (hτ : (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1) :
    u x = ∫ ω, u (stoppedValue X (hittingAfter X A 1) ω) ∂(P x : Measure Ω) := by
  let μ : Measure Ω := (P x : Measure Ω)
  let τ₀ : Ω → ℕ∞ := hittingAfter X A 0
  let Y : ℕ → Ω → ℝ := fun n ω ↦ u (X n ω)
  let hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ κ ^ n) P X := inferInstance
  have hstart : ∀ᵐ ω ∂μ, X 0 ω = x :=
    initialState_ae_eq_start (P := P) (X := X) (κ := κ) hReal x
  have hτ1_ae_ne_top : ∀ᵐ ω ∂μ, hittingAfter X A 1 ω ≠ ⊤ :=
    hittingAfter_one_ae_ne_top_of_prob_eq_one
      (P := P) (X := X) (κ := κ) (A := A) (x := x) hReal hτ
  have hτ01_ae : ∀ᵐ ω ∂μ, τ₀ ω = hittingAfter X A 1 ω := by
    simpa [τ₀] using
      firstEntranceTimeFromZero_ae_eq_hittingAfter_one
        (P := P) (X := X) (A := A) (x := x) hx hstart
  have hτ0_ae_ne_top : ∀ᵐ ω ∂μ, τ₀ ω ≠ ⊤ := by
    simpa [τ₀] using
      firstEntranceTimeFromZero_ae_ne_top
        (P := P) (X := X) (A := A) (x := x) hτ01_ae hτ1_ae_ne_top
  have htrunc :
      ∀ n,
        ∫ ω, truncatedStoppedPotential (X := X) A u n ω ∂μ = u x :=
    truncatedStoppedPotential_expectation_eq_start
      (P := P) (X := X) (κ := κ) (A := A) (u := u) (x := x)
      hu_bdd hu_harmonic hstart
  have hlimit_eq :
      ∫ ω, stoppedPotentialAtFirstEntrance (X := X) A u ω ∂μ = u x := by
    simpa [μ] using
      truncatedStoppedPotentialIntegral_eq_stoppedValue
        (P := P) (X := X) (A := A) (u := u) (x := x) hReal
        hu_bdd hτ0_ae_ne_top htrunc
  have hvalue_ae :
      (fun ω ↦ stoppedPotentialAtFirstEntrance (X := X) A u ω) =ᵐ[μ]
        fun ω ↦ u (stoppedValue X τ₀ ω) := by
    simpa [τ₀] using
      stoppedPotentialAtFirstEntrance_ae_eq_u_stoppedValue
        (P := P) (X := X) (A := A) (u := u) (x := x)
  have htransport_ae :
      (fun ω ↦ u (stoppedValue X τ₀ ω)) =ᵐ[μ]
        fun ω ↦ u (stoppedValue X (hittingAfter X A 1) ω) := by
    simpa [τ₀] using
      u_stoppedValue_firstEntrance_transport_ae
        (P := P) (X := X) (A := A) (u := u) (x := x) hτ01_ae
  calc
    u x = ∫ ω, stoppedPotentialAtFirstEntrance (X := X) A u ω ∂μ := hlimit_eq.symm
    _ = ∫ ω, u (stoppedValue X τ₀ ω) ∂μ := integral_congr_ae hvalue_ae
    _ = ∫ ω, u (stoppedValue X (hittingAfter X A 1) ω) ∂μ := integral_congr_ae htransport_ae

end GeneralKernel

section MatrixMaximumPrinciple

variable {E : Type u} {Ω : Type v} [MeasurableSpace Ω]

variable {p : E → E → ℝ≥0∞} {P : E → ProbabilityMeasure Ω} {X : ℕ → Ω → E}
variable [MeasurableSpace E] [DiscreteMeasurableSpace E]
variable [IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X]
variable {A : Set E} {f : E → ℝ} {x₀ : E}

include p in
/-- Every state belongs to its own first-hit positivity set `S_A x₀`
because the process starts from `x₀` at time `0`. -/
public theorem self_mem_S_A {x₀ : E} :
    x₀ ∈ S_A P X A x₀ := by
  -- Proof comment: the event defining `F_A x₀ x₀` already occurs at time `0` on the sure event
  -- `X 0 = x₀`.
  let hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hstart_one : (P x₀ : Measure Ω) (X 0 ⁻¹' ({x₀} : Set E)) = 1 :=
    (mem_ae_iff_prob_eq_one (hReal.measurable_process 0 (measurableSet_singleton x₀))).mp
      (initialState_ae_eq_start hReal x₀)
  let hitNow : Set Ω :=
    {ω | hittingAfter X (insert x₀ A) 0 ω < ⊤ ∧
        stoppedValue X (hittingAfter X (insert x₀ A) 0) ω = x₀}
  have hsubset : X 0 ⁻¹' ({x₀} : Set E) ⊆ hitNow := by
    -- Proof comment: on `X 0 = x₀`, the first hit of `insert x₀ A` happens immediately at `x₀`.
    intro ω hω
    have hx0 : X 0 ω = x₀ := by simpa using hω
    have hτ0 : hittingAfter X (insert x₀ A) 0 ω = 0 := by
      refine le_antisymm ?_ (le_hittingAfter (u := X) (s := insert x₀ A) (n := 0) ω)
      exact hittingAfter_le_of_mem (by simp) (by simp [hx0])
    constructor
    · simp [hτ0]
    · simpa [hitNow, stoppedValue, hτ0] using hω
  have hhitNow : (P x₀ : Measure Ω) hitNow = 1 := by
    refine le_antisymm ?_ ?_
    · calc
        (P x₀ : Measure Ω) hitNow ≤ (P x₀ : Measure Ω) Set.univ := measure_mono (by simp)
        _ = 1 := by simp
    · calc
        1 = (P x₀ : Measure Ω) (X 0 ⁻¹' ({x₀} : Set E)) := hstart_one.symm
        _ ≤ (P x₀ : Measure Ω) hitNow := measure_mono hsubset
  have hreal_pos : 0 < (P x₀ : Measure Ω).real hitNow := by
    rw [Measure.real_def, hhitNow]
    norm_num
  rw [mem_S_A_iff]
  exact hreal_pos

include p in
/-- A global greatest value of `f` restricts to a greatest value on
the first-hit positivity set `S_A(x₀)`. -/
private theorem isGreatest_image_S_A_of_isGreatest_range
    (hmax : IsGreatest (Set.range f) (f x₀)) :
    IsGreatest (f '' S_A P X A x₀) (f x₀) := by
  refine ⟨⟨x₀, self_mem_S_A (p := p) (P := P) (X := X) (A := A), rfl⟩, ?_⟩
  -- Proof comment: every value coming from `S_A(x₀)` is in the global range of `f`.
  rintro _ ⟨z, _, rfl⟩
  exact hmax.2 ⟨z, rfl⟩

include p in
/-- If `y ∈ S_A(x₀)`, then one deterministic exact-time slice of the
first-hit event for `insert y A` already has positive `P x₀`-measure. -/
private theorem existsPosMeasureExactFirstHitSliceOfMemSA
    {y : E} (hy : y ∈ S_A P X A x₀) :
    ∃ n : ℕ,
      0 <
        (P x₀ : Measure Ω)
          {ω | hittingAfter X (insert y A) 0 ω = n ∧
              stoppedValue X (hittingAfter X (insert y A) 0) ω = y} := by
  let event : Set Ω := firstEntranceAtStateEvent X A y
  let slice : ℕ → Set Ω := fun n ↦
    {ω | hittingAfter X (insert y A) 0 ω = n ∧
        stoppedValue X (hittingAfter X (insert y A) 0) ω = y}
  have hEvent_pos : 0 < (P x₀ : Measure Ω) event := by
    -- Proof comment: `y ∈ S_A(x₀)` is exactly the positivity of the defining first-hit event.
    rw [mem_S_A_iff, F_A, Measure.real_def] at hy
    by_contra hEvent_pos
    have hzero : (P x₀ : Measure Ω) event = 0 := le_antisymm (le_of_not_gt hEvent_pos) bot_le
    rw [hzero, ENNReal.toReal_zero] at hy
    exact lt_irrefl _ hy
  have hEvent_ne_zero : (P x₀ : Measure Ω) event ≠ 0 := by
    exact ne_of_gt hEvent_pos
  have hEvent_union : event = ⋃ n : ℕ, slice n := by
    ext ω
    constructor
    · intro hω
      have hτ_ne_top : hittingAfter X (insert y A) 0 ω ≠ ⊤ := ne_of_lt hω.1
      lift hittingAfter X (insert y A) 0 ω to ℕ using hτ_ne_top with n hn
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      constructor
      · exact hn.symm
      · exact hω.2
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      refine ⟨?_, hn.2⟩
      rw [hn.1]
      simp
  obtain ⟨n, hn_pos⟩ :=
    exists_measure_pos_of_not_measure_iUnion_null
      (μ := (P x₀ : Measure Ω)) (s := slice) (by
        simpa [hEvent_union] using hEvent_ne_zero)
  exact ⟨n, by exact_mod_cast hn_pos⟩

include p in
/-- An exact-time slice of the first hit of `insert y A` at `y`
forces the deterministically truncated stopped value at time `n` to equal `y`. -/
private theorem exactFirstHitSlice_subset_truncatedStoppedValueEq
    (n : ℕ) (y : E) :
    {ω | hittingAfter X (insert y A) 0 ω = n ∧
        stoppedValue X (hittingAfter X (insert y A) 0) ω = y} ⊆
      {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} := by
  intro ω hω
  have hXn : X n ω = y := by
    have hvalue := hω.2
    rw [stoppedValue, hω.1] at hvalue
    exact hvalue
  by_cases hyA : y ∈ A
  · -- Proof comment: if `y ∈ A`, then `insert y A = A`, so both stopping surfaces coincide.
    have hτA_eq : hittingAfter X A 0 ω = n := by
      simpa [hyA, Set.insert_eq_of_mem] using hω.1
    have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = (n : WithTop ℕ) := by
      rw [hτA_eq]
      exact min_self _
    change stoppedProcess X (hittingAfter X A 0) n ω = y
    exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).trans hXn
  · -- Proof comment: otherwise no `A`-hit can occur by time `n`, so the deterministic
    -- truncation still reads the raw time-`n` state `y`.
    by_cases hτA_top : hittingAfter X A 0 ω = ⊤
    · change stoppedProcess X (hittingAfter X A 0) n ω = y
      have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = (n : WithTop ℕ) :=
        min_eq_left (hτA_top ▸ le_top)
      exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).trans hXn
    · have hτA_ne_top : hittingAfter X A 0 ω ≠ ⊤ := hτA_top
      lift hittingAfter X A 0 ω to ℕ using hτA_ne_top with m hm
      have hm_memA : X m ω ∈ A := by
        have hτA_ne_top' : hittingAfter X A 0 ω ≠ ⊤ := by
          rw [← hm]
          simp
        have hmem :
            X (hittingAfter X A 0 ω).untopA ω ∈ A := by
          simpa [stoppedValue] using
            hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 0) (ω := ω) hτA_ne_top'
        have hm_idx : (hittingAfter X A 0 ω).untopA = m := by
          rw [← hm, WithTop.untopA_eq_untop (by simp)]
          exact (WithTop.untop_eq_iff (by simp)).2 rfl
        simpa [hm_idx] using hmem
      have hm_gt : n < m := by
        by_contra hm_not_gt
        have hm_le : m ≤ n := le_of_not_gt hm_not_gt
        have hinsert_le :
            hittingAfter X (insert y A) 0 ω ≤ m := by
          exact
            hittingAfter_le_of_mem (u := X) (s := insert y A) (n := 0) (ω := ω)
              (Nat.zero_le m) (by simp [hm_memA])
        have hn_le_m : (n : ℕ∞) ≤ m := by
          simpa [hω.1] using hinsert_le
        have hmn : m = n := by
          exact le_antisymm (by exact_mod_cast hm_le) (by exact_mod_cast hn_le_m)
        have hXnA : X n ω ∈ A := by simpa [hmn] using hm_memA
        exact hyA (by simpa [hXn] using hXnA)
      have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = (n : WithTop ℕ) := by
        have hm_gt' : (n : ℕ∞) < m := by exact_mod_cast hm_gt
        have hle : (n : ℕ∞) ≤ hittingAfter X A 0 ω := by
          rw [← hm]
          exact le_of_lt hm_gt'
        exact min_eq_left hle
      change stoppedProcess X (hittingAfter X A 0) n ω = y
      exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).trans hXn

include p in
/-- On an exact-time first-hit slice for `insert y A`, the raw time-`n`
state is already `y`. -/
private theorem exactFirstHitSlice_subset_timeStateEq
    (n : ℕ) (y : E) :
    {ω | hittingAfter X (insert y A) 0 ω = n ∧
        stoppedValue X (hittingAfter X (insert y A) 0) ω = y} ⊆
      {ω | X n ω = y} := by
  intro ω hω
  -- Proof comment: once the hitting time is known to be exactly `n`, `stoppedValue` is just the
  -- value of the path at time `n`.
  have hvalue := hω.2
  rw [stoppedValue, hω.1] at hvalue
  exact hvalue

include p in
/-- If `z ∉ A` and the first hit of `insert z A` occurs exactly at time
`n`, then the chain has not hit `A` by time `n`. -/
private theorem exactFirstHitOutside_lt_hittingAfter
    {n : ℕ} {z : E} (hzA : z ∉ A) {ω : Ω}
    (hω : hittingAfter X (insert z A) 0 ω = n ∧
      stoppedValue X (hittingAfter X (insert z A) 0) ω = z) :
    (n : ℕ∞) < hittingAfter X A 0 ω := by
  have hXn : X n ω = z := by
    -- Proof comment: on the exact-time slice, the stopped value is just the raw time-`n` state.
    exact exactFirstHitSlice_subset_timeStateEq (p := p) (X := X) (A := A) n z hω
  by_contra hnot_lt
  have hτA_le : hittingAfter X A 0 ω ≤ (n : ℕ∞) := le_of_not_gt hnot_lt
  have hτA_lt_top : hittingAfter X A 0 ω < ⊤ := by
    exact lt_of_le_of_lt hτA_le (by simp : (n : ℕ∞) < ⊤)
  lift hittingAfter X A 0 ω to ℕ using hτA_lt_top.ne with m hm
  have hm_ne_top : hittingAfter X A 0 ω ≠ ⊤ := by
    simpa [hm] using hτA_lt_top.ne
  have hm_memA' :
      X (hittingAfter X A 0 ω).untopA ω ∈ A := by
    simpa [stoppedValue] using
      hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 0) (ω := ω) hm_ne_top
  have hm_idx : (hittingAfter X A 0 ω).untopA = m := by
    rw [← hm, WithTop.untopA_eq_untop (by simp)]
    exact (WithTop.untop_eq_iff (by simp)).2 rfl
  have hm_memA : X m ω ∈ A := by
    simpa [hm_idx] using hm_memA'
  have hm_le_n' : (m : ℕ∞) ≤ (n : ℕ∞) := by
    exact hτA_le
  have hinsert_le : hittingAfter X (insert z A) 0 ω ≤ m := by
    -- Proof comment: any realized hit of `A` is already a hit of `insert z A`.
    exact
      hittingAfter_le_of_mem (u := X) (s := insert z A) (n := 0) (ω := ω)
        (Nat.zero_le m) (by simp [hm_memA])
  have hn_le_m' : (n : ℕ∞) ≤ (m : ℕ∞) := by
    simpa [hω.1] using hinsert_le
  have hmn : m = n := by
    exact ENat.natCast_inj.mp <| le_antisymm hm_le_n' hn_le_m'
  have hXnA : X n ω ∈ A := by
    simpa [hmn] using hm_memA
  exact hzA (by simpa [hXn] using hXnA)
include p in
/-- If an exact first-hit slice for `insert z A` is extended by one
step to the state `w`, then the stopped-on-`A` deterministic truncation at time `n + 1` also
lands at `w`. -/
private theorem exactFirstHitSlice_stepEvent_subset_truncatedStoppedValueSucc
    {n : ℕ} {z w : E} (hzA : z ∉ A) :
    ({ω | hittingAfter X (insert z A) 0 ω = n ∧
        stoppedValue X (hittingAfter X (insert z A) 0) ω = z} ∩ {ω | X (n + 1) ω = w}) ⊆
      {ω | stoppedProcess X (hittingAfter X A 0) (n + 1) ω = w} := by
  intro ω hω
  rcases hω with ⟨hslice, hstep⟩
  have hpre :
      (n : ℕ∞) < hittingAfter X A 0 ω :=
    exactFirstHitOutside_lt_hittingAfter
      (p := p) (X := X) (A := A) hzA hslice
  have htrunc :
      stoppedProcess X (hittingAfter X A 0) (n + 1) ω = X (n + 1) ω :=
    by
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_comm]
      exact stoppedValue_min_const_succ_eq_time_on_preHit (Y := X) (τ := hittingAfter X A 0) n hpre
  have hstep' : X (n + 1) ω = w := by
    simpa using hstep
  simpa [htrunc] using hstep'

/-- Once the first entrance time is at most `n`, the `n` and `n + 1`
deterministic truncations agree. -/
private theorem truncatedStoppedValueOnA_succ_eqOn_postHit
    (n : ℕ) :
    Set.EqOn
      (stoppedProcess X (hittingAfter X A 0) (n + 1))
      (stoppedProcess X (hittingAfter X A 0) n)
      {ω | hittingAfter X A 0 ω ≤ n} := by
  intro ω hω
  -- Proof comment: once `τ_A ≤ n`, both deterministic cutoffs reduce to the same stopped index.
  have hmin_n : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = hittingAfter X A 0 ω :=
    min_eq_right hω
  have hτ_le_succ : hittingAfter X A 0 ω ≤ ((n + 1 : ℕ) : ℕ∞) := by
    exact le_trans hω (show (n : ℕ∞) ≤ ((n + 1 : ℕ) : ℕ∞) by simp)
  have hmin_succ :
      min (((n + 1 : ℕ) : WithTop ℕ)) (hittingAfter X A 0 ω) = hittingAfter X A 0 ω :=
    min_eq_right hτ_le_succ
  exact congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) (hmin_succ.trans hmin_n.symm)

include p in
/-- If the deterministic truncation of the chain stopped on `A`
equals `z`, then the trajectory has already realized the first-hit event defining `F_A x₀ z`. -/
private theorem truncatedStoppedOnAValueEvent_subset_firstHitAtStateEvent
    (n : ℕ) (z : E) :
    {ω | stoppedProcess X (hittingAfter X A 0) n ω = z} ⊆
      firstEntranceAtStateEvent X A z := by
  intro ω hω
  change stoppedProcess X (hittingAfter X A 0) n ω = z at hω
  rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue] at hω
  by_cases hzA : z ∈ A
  · have hnot_pre : ¬ (n : ℕ∞) < hittingAfter X A 0 ω := by
      intro hlt
      have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = (n : WithTop ℕ) := min_eq_left (le_of_lt hlt)
      have hXn : X n ω = z := by
        exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).symm.trans hω
      have hnotA :
          X n ω ∉ A :=
        notMem_of_lt_hittingAfter (u := X) (s := A) (n := 0) (ω := ω) (k := n) hlt (by simp)
      exact hnotA (by simpa [hXn] using hzA)
    have hτA_le : hittingAfter X A 0 ω ≤ n := by
      exact le_of_not_gt hnot_pre
    have hτ_event :
        hittingAfter X (insert z A) 0 ω < ⊤ := by
      simpa [hzA, Set.insert_eq_of_mem] using lt_of_le_of_lt hτA_le (by simp)
    have hvalue :
        stoppedValue X (hittingAfter X (insert z A) 0) ω = z := by
        have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = hittingAfter X A 0 ω :=
          min_eq_right hτA_le
        rw [Set.insert_eq_of_mem hzA]
        exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).symm.trans hω
    exact ⟨hτ_event, hvalue⟩
  · have hpre : (n : ℕ∞) < hittingAfter X A 0 ω := by
      by_contra hnot_pre
      have hτA_le : hittingAfter X A 0 ω ≤ n := le_of_not_gt hnot_pre
      have hτ_event :
          hittingAfter X A 0 ω < ⊤ := lt_of_le_of_lt hτA_le (by simp)
      have hmemA :
          stoppedValue X (hittingAfter X A 0) ω ∈ A := by
        simpa [stoppedValue] using
          hittingAfter_mem_set_of_ne_top (u := X) (s := A) (n := 0) (ω := ω) hτ_event.ne
      have hvalueA :
          stoppedValue X (fun ω' ↦ min (hittingAfter X A 0 ω') (n : ℕ∞)) ω ∈ A := by
        have hmin : min (hittingAfter X A 0 ω) (n : ℕ∞) = hittingAfter X A 0 ω :=
          min_eq_left hτA_le
        simpa [stoppedValue, hmin] using hmemA
      have hω' : stoppedValue X (fun ω' ↦ min (hittingAfter X A 0 ω') (n : ℕ∞)) ω = z := by
        have hmin : min (hittingAfter X A 0 ω) (n : WithTop ℕ) =
            min (n : WithTop ℕ) (hittingAfter X A 0 ω) := min_comm _ _
        exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).trans hω
      exact hzA (hω' ▸ hvalueA)
    have hτ_insert_le :
        hittingAfter X (insert z A) 0 ω ≤ n := by
      exact
        hittingAfter_le_of_mem (u := X) (s := insert z A) (n := 0) (ω := ω)
          (by simp) (by
            have hmin : min (n : WithTop ℕ) (hittingAfter X A 0 ω) = (n : WithTop ℕ) := min_eq_left (le_of_lt hpre)
            have hXn : X n ω = z := by
              exact (congrArg (fun t : WithTop ℕ ↦ X t.untopA ω) hmin).symm.trans hω
            simp [hXn])
    have hτ_insert_lt : hittingAfter X (insert z A) 0 ω < ⊤ :=
      lt_of_le_of_lt hτ_insert_le (by simp)
    have hinsert_mem :
        stoppedValue X (hittingAfter X (insert z A) 0) ω ∈ insert z A := by
      simpa [stoppedValue] using
        hittingAfter_mem_set_of_ne_top
          (u := X) (s := insert z A) (n := 0) (ω := ω) hτ_insert_lt.ne
    have hnotA :
        stoppedValue X (hittingAfter X (insert z A) 0) ω ∉ A := by
      intro hA
      lift hittingAfter X (insert z A) 0 ω to ℕ using hτ_insert_lt.ne with m hm
      have hm_memA : X m ω ∈ A := by
        have hmem :
            X (hittingAfter X (insert z A) 0 ω).untopA ω ∈ A := by
          simpa [stoppedValue] using hA
        have hm_idx : (hittingAfter X (insert z A) 0 ω).untopA = m := by
          rw [← hm, WithTop.untopA_eq_untop (by simp)]
          exact (WithTop.untop_eq_iff (by simp)).2 rfl
        simpa [hm_idx] using hmem
      have hτA_le : hittingAfter X A 0 ω ≤ m := by
        exact
          hittingAfter_le_of_mem (u := X) (s := A) (n := 0) (ω := ω)
            (Nat.zero_le m) hm_memA
      have hm_le_n' : (m : ℕ∞) ≤ (n : ℕ∞) := by
        exact hτ_insert_le
      have hτA_le_n : hittingAfter X A 0 ω ≤ (n : ℕ∞) := by
        exact le_trans hτA_le hm_le_n'
      exact (not_lt_of_ge hτA_le_n) hpre
    rcases hinsert_mem with hEq | hA
    · exact ⟨hτ_insert_lt, by simpa [hEq]⟩
    · exact False.elim (hnotA hA)

include p in
/-- A positive atom of the deterministic truncation law already lies in
the first-hit positivity set `S_A(x₀)`. -/
private theorem mem_S_A_of_truncatedStoppedValueEvent
    (n : ℕ) {z : E}
    (hz :
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = z}) :
    z ∈ S_A P X A x₀ := by
  rw [mem_S_A_iff, F_A, Measure.real_def]
  have hmono :
      (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = z}
        ≤
      (P x₀ : Measure Ω) (firstEntranceAtStateEvent X A z) := by
    exact measure_mono <|
      truncatedStoppedOnAValueEvent_subset_firstHitAtStateEvent
        (p := p) (X := X) (A := A) n z
  have hpos_event : 0 < (P x₀ : Measure Ω) (firstEntranceAtStateEvent X A z) :=
    lt_of_lt_of_le hz hmono
  exact ENNReal.toReal_pos hpos_event.ne' (measure_ne_top _ _)

include p in
/-- Every state in `S_A(x₀)` already carries positive singleton mass in
some deterministic-time law of the realized chain. -/
private theorem existsPosTimeStateMassOfMemSA
    {y : E} (hy : y ∈ S_A P X A x₀) :
    ∃ n : ℕ, 0 < ((discreteMatrixKernel p ^ n) x₀) ({y} : Set E) := by
  obtain ⟨n, hn_pos⟩ :=
    existsPosMeasureExactFirstHitSliceOfMemSA
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) hy
  have htime_pos : 0 < (P x₀ : Measure Ω) {ω | X n ω = y} := by
    -- Proof comment: the exact first-hit slice is contained in the ordinary time-`n` singleton
    -- event, so its positive mass survives after forgetting the earlier path constraints.
    refine lt_of_lt_of_le hn_pos ?_
    exact measure_mono <|
      exactFirstHitSlice_subset_timeStateEq
        (p := p) (X := X) (A := A) n y
  refine ⟨n, ?_⟩
  -- Proof comment: identify the time-`n` singleton event with the singleton mass of the pushed
  -- forward law, then use the realization axiom for the `n`-step kernel row.
  calc
    0 < (P x₀ : Measure Ω) {ω | X n ω = y} := htime_pos
    _ = ((P x₀ : Measure Ω).map (X n)) ({y} : Set E) := by
          have hset : X n ⁻¹' ({y} : Set E) = {ω | X n ω = y} := by
            ext ω
            simp
          rw [← hset]
          exact (Measure.map_apply
              ((inferInstance : IsMarkovProcessRealization
                (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process n)
              (measurableSet_singleton y)).symm
    _ = ((discreteMatrixKernel p ^ n) x₀) ({y} : Set E) := by
          exact congrArg (fun ν : Measure E ↦ ν ({y} : Set E))
            ((inferInstance : IsMarkovProcessRealization
              (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).transition_eq x₀ n)

include p P X in
/-- A realized one-step transition matrix is stochastic. -/
private theorem stochasticMatrix_of_realization :
    IsStochasticMatrix p := by
  let hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  intro x
  -- Proof comment: the realized time-`1` kernel is Markov, so its row mass is `1`.
  calc
    ∑' y : E, p x y = discreteMatrixKernel p x Set.univ := by
      symm
      rw [discreteMatrixKernel_univ]
    _ = ((fun n : ℕ ↦ discreteMatrixKernel p ^ n) 1) x Set.univ := by
      simp
    _ = 1 := by
      exact ((hReal.semigroup.isMarkovKernel 1).isProbabilityMeasure x).measure_univ

include p P X in
/-- The first entrance time `hittingAfter X A 0` is a stopping time for
the natural filtration of the realized chain. -/
private theorem hittingAfter_zero_isStoppingTime
    (A : Set E) :
    IsStoppingTime (processFiltration X) (hittingAfter X A 0) := by
  let hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  -- Proof comment: hitting times of measurable sets are stopping times for the natural history.
  simpa using
    Adapted.isStoppingTime_hittingAfter
      (u := X) (s := A) (n := 0) (adapted_processFiltration hReal)
      MeasurableSet.of_discrete

include p P X in
/-- Exact first-hit slices are measurable at the corresponding
deterministic time. -/
private theorem measurableSet_exactFirstHitSlice_processFiltration
    (n : ℕ) (y : E) :
    MeasurableSet[processFiltration X n]
      {ω | hittingAfter X (insert y A) 0 ω = n ∧
          stoppedValue X (hittingAfter X (insert y A) 0) ω = y} := by
  let hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  let τ : Ω → ℕ∞ := hittingAfter X (insert y A) 0
  have hτ_stop : IsStoppingTime (processFiltration X) τ := by
    -- Proof comment: hitting times of measurable sets are stopping times for adapted processes.
    simpa [τ] using
      Adapted.isStoppingTime_hittingAfter
        (u := X) (s := insert y A) (n := 0) (adapted_processFiltration hReal) MeasurableSet.of_discrete
  have hτ_slice :
      MeasurableSet[processFiltration X n] {ω | τ ω = n} :=
    hτ_stop.measurableSet_eq n
  have hXn_meas :
      Measurable[processFiltration X n] (X n) :=
    adapted_processFiltration hReal n
  have hstate :
      MeasurableSet[processFiltration X n] (X n ⁻¹' ({y} : Set E)) := by
    simpa using hXn_meas (MeasurableSet.singleton y)
  -- Proof comment: on the slice `{τ = n}`, the stopped value is exactly `X n`.
  have hslice_eq :
      {ω | hittingAfter X (insert y A) 0 ω = n ∧
          stoppedValue X (hittingAfter X (insert y A) 0) ω = y} =
        ({ω | τ ω = n} ∩ X n ⁻¹' ({y} : Set E)) := by
    ext ω
    constructor
    · intro hω
      refine ⟨hω.1, ?_⟩
      have hτ_untop : (τ ω).untopA = n := by
        have h := congrArg WithTop.untopA hω.1
        exact h
      simpa [τ, stoppedValue, hτ_untop] using hω.2
    · intro hω
      refine ⟨hω.1, ?_⟩
      have hXn : X n ω = y := by
        simpa using hω.2
      have hτ_untop : (τ ω).untopA = n := by
        have h := congrArg WithTop.untopA hω.1
        exact h
      simpa [τ, stoppedValue, hτ_untop] using hXn
  rw [hslice_eq]
  exact hτ_slice.inter hstate

/-- If a time-`n` history event already forces the current state to be
`y`, then intersecting it with a deterministic future singleton event factors through the
corresponding step mass from `y`. -/
private theorem measure_inter_prefix_stepEvent_eq_mul
    {x y z : E} {A : Set Ω} {n m : ℕ}
    (hA_meas : MeasurableSet[generatedFiltrationSpace X n] A)
    (hA_sub : A ⊆ {ω | X n ω = y}) :
    (P x : Measure Ω).real (A ∩ {ω | X (n + m) ω = z}) =
      (((discreteMatrixKernel p) ^ m) y ({z} : Set E)).toReal * (P x : Measure Ω).real A := by
  let μ : Measure Ω := P x
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  let B : Set Ω := X (n + m) ⁻¹' ({z} : Set E)
  have hB_meas : MeasurableSet B := by
    simpa [B] using (hReal.measurable_process (n + m)) (MeasurableSet.singleton z)
  have hFiltration_le : generatedFiltrationSpace X n ≤ ‹MeasurableSpace Ω› := by
    refine iSup₂_le fun k hk ↦ ?_
    exact (hReal.measurable_process k).comap_le
  have hA_measAmbient : MeasurableSet A := by
    -- Proof comment: generated histories live inside the ambient measurable space.
    dsimp [LE.le] at hFiltration_le
    exact hFiltration_le (s := A) hA_meas
  have hMarkovGenerated :
      μ⟦B | generatedFiltrationSpace X n⟧ =ᵐ[μ]
        fun ω ↦ (((discreteMatrixKernel p) ^ m) (X n ω)).real ({z} : Set E) := by
    simpa [μ, B, add_comm] using
      hReal.markov_property x (A := ({z} : Set E)) (MeasurableSet.singleton z) n m
  have hIndicatorIntegrable : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  -- Proof comment: integrate the deterministic-time Markov identity over `A`, then freeze the
  -- transition row because `A` already fixes the state at time `n`.
  calc
    μ.real (A ∩ {ω | X (n + m) ω = z}) = μ.real (A ∩ B) := by congr 2
    _ =
        ∫ ω in A, (μ⟦B | generatedFiltrationSpace X n⟧) ω ∂ μ := by
          rw [setIntegral_condExp hFiltration_le hIndicatorIntegrable hA_meas,
            ← integral_indicator hA_measAmbient]
          symm
          simpa only [Set.indicator_indicator, smul_eq_mul, mul_one] using
            integral_indicator_const (μ := μ) (1 : ℝ) (hA_measAmbient.inter hB_meas)
    _ = ∫ ω in A, (((discreteMatrixKernel p) ^ m) (X n ω)).real ({z} : Set E) ∂ μ := by
          exact integral_congr_ae hMarkovGenerated.restrict
    _ = ∫ _ in A, (((discreteMatrixKernel p) ^ m) y ({z} : Set E)).toReal ∂ μ := by
          refine integral_congr_ae ?_
          filter_upwards [self_mem_ae_restrict (μ := μ) (s := A) hA_measAmbient] with ω hω
          have hω : X n ω = y := hA_sub hω
          rw [hω]
          rfl
    _ = (((discreteMatrixKernel p) ^ m) y ({z} : Set E)).toReal * μ.real A := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]

include p P X in
/-- The mass of a history event fixing the present state and a future singleton factors
as the transition mass times the history event mass. -/
private theorem measure_inter_prefix_stepEvent_eq_mul_ennreal
    {x y z : E} {A : Set Ω} {n m : ℕ}
    (hA_meas : MeasurableSet[generatedFiltrationSpace X n] A)
    (hA_sub : A ⊆ {ω | X n ω = y}) :
    (P x : Measure Ω) (A ∩ {ω | X (n + m) ω = z}) =
      (((discreteMatrixKernel p) ^ m) y ({z} : Set E)) * (P x : Measure Ω) A := by
  have hstep :
      (P x : Measure Ω).real (A ∩ {ω | X (n + m) ω = z}) =
        (((discreteMatrixKernel p) ^ m) y ({z} : Set E)).toReal * (P x : Measure Ω).real A :=
    measure_inter_prefix_stepEvent_eq_mul (p := p) (P := P) (X := X) hA_meas hA_sub
  have hleft_ne_top :
      (P x : Measure Ω) (A ∩ {ω | X (n + m) ω = z}) ≠ ⊤ :=
    measure_ne_top _ _
  have hReal : IsMarkovProcessRealization
      (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X := inferInstance
  have hrow_ne_top : ((discreteMatrixKernel p) ^ m) y ({z} : Set E) ≠ ⊤ := by
    apply ne_of_lt
    calc
      ((discreteMatrixKernel p) ^ m) y ({z} : Set E) ≤
          ((discreteMatrixKernel p) ^ m) y Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := ((hReal.semigroup.isMarkovKernel m).isProbabilityMeasure y).measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  have hright_ne_top :
      (((discreteMatrixKernel p) ^ m) y ({z} : Set E)) * (P x : Measure Ω) A ≠ ⊤ := by
    exact ENNReal.mul_ne_top hrow_ne_top (measure_ne_top _ _)
  -- Proof comment: both event masses are finite, so equality of their `toReal` values upgrades
  -- back to equality in `ℝ≥0∞`.
  exact (ENNReal.toReal_eq_toReal_iff' hleft_ne_top hright_ne_top).mp <| by
    simpa only [Measure.real_def, ENNReal.toReal_mul] using hstep

include p P X in
/-- Restricting to a time-`n` history event and then pushing forward by
`X (n + 1)` agrees with first pushing forward by `X n` and then composing with the one-step
kernel. -/
private theorem restrictMap_succ_eq_discreteKernelComp_local
    (x : E) (n : ℕ) {s : Set Ω} (hs : MeasurableSet[processFiltration X n] s) :
    ((P x : Measure Ω).restrict s).map (X (n + 1)) =
      (discreteMatrixKernel p) ∘ₘ (((P x : Measure Ω).restrict s).map (X n)) := by
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  have hMarkov : IsMarkovKernel (discreteMatrixKernel p) := by
    simpa only [pow_one] using hReal.semigroup.isMarkovKernel 1
  have hs_generated : MeasurableSet[generatedFiltrationSpace X n] s := by
    have hle : processFiltration X n ≤ generatedFiltrationSpace X n := by
      rw [processFiltration_apply]
      exact inf_le_right
    exact hle s hs
  refine @restrictMap_succ_eq_kernelComp_of_oneStep E _ Ω _
    (discreteMatrixKernel p) hMarkov P X hReal.measurable_process
    (fun y B hB k ↦ ?_) x n s hs_generated
  simpa only [pow_one, Nat.one_add] using hReal.markov_property y (A := B) hB k 1

/-- From a state in `S_A P X A x₀` outside `A`, any positive one-step transition
lands in `S_A P X A x₀`, including transitions into `A`. -/
public theorem mem_S_A_of_positiveTransition
    {z w : E} (hzA : z ∉ A) (hzS : z ∈ S_A P X A x₀)
    (hzw : 0 < (discreteMatrixKernel p) z ({w} : Set E)) :
    w ∈ S_A P X A x₀ := by
  obtain ⟨n, hn_pos⟩ :=
    existsPosMeasureExactFirstHitSliceOfMemSA
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) hzS
  let slice : Set Ω :=
    {ω | hittingAfter X (insert z A) 0 ω = n ∧
        stoppedValue X (hittingAfter X (insert z A) 0) ω = z}
  have hslice_meas :
      MeasurableSet[generatedFiltrationSpace X n] slice := by
    -- Proof comment: the exact first-hit slice is already measurable at deterministic time `n`.
    have hslice_proc :
        MeasurableSet[processFiltration X n] slice := by
      simpa [slice] using
        measurableSet_exactFirstHitSlice_processFiltration
          (p := p) (P := P) (X := X) (A := A) n z
    exact (show processFiltration X n ≤ generatedFiltrationSpace X n from inf_le_right) slice hslice_proc
  have hslice_sub : slice ⊆ {ω | X n ω = z} := by
    -- Proof comment: on the exact slice, the stopped value at time `n` is the raw time-`n`
    -- coordinate.
    simpa [slice] using
      exactFirstHitSlice_subset_timeStateEq
        (p := p) (X := X) (A := A) n z
  have hstep :
      (P x₀ : Measure Ω) (slice ∩ {ω | X (n + 1) ω = w}) =
        (discreteMatrixKernel p z ({w} : Set E)) * (P x₀ : Measure Ω) slice := by
    simpa [slice] using
      measure_inter_prefix_stepEvent_eq_mul_ennreal
        (p := p) (P := P) (X := X) (x := x₀) (y := z) (z := w) (A := slice) (n := n) (m := 1)
        hslice_meas hslice_sub
  have hstep_pos :
      0 < (P x₀ : Measure Ω) (slice ∩ {ω | X (n + 1) ω = w}) := by
    rw [hstep]
    exact ENNReal.mul_pos hzw.ne' (ne_of_gt hn_pos)
  have htrunc_pos :
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) (n + 1) ω = w} := by
    refine lt_of_lt_of_le hstep_pos ?_
    exact measure_mono <|
      exactFirstHitSlice_stepEvent_subset_truncatedStoppedValueSucc
        (p := p) (X := X) (A := A) hzA
  exact
    mem_S_A_of_truncatedStoppedValueEvent
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) (n + 1) htrunc_pos

include p in
/-- A positive atom of the pre-hit current-state law already lies outside
`A` and gives a positive atom of the deterministically truncated stopped chain. -/
private theorem preHitStateAtom_yieldsTruncAtom
    (n : ℕ) {y : E}
    (hy :
      0 <
        (P x₀ : Measure Ω)
          ({ω | (n : ℕ∞) < hittingAfter X A 0 ω} ∩ {ω | X n ω = y})) :
    y ∉ A ∧
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} := by
  let μ : Measure Ω := (P x₀ : Measure Ω)
  let pre : Set Ω := {ω | (n : ℕ∞) < hittingAfter X A 0 ω}
  have hyA : y ∉ A := by
    -- Proof comment: on the pre-hit slice the time-`n` state is still outside `A`, so a positive
    -- atom at `y` rules out `y ∈ A`.
    intro hyA
    have hsubset_empty : pre ∩ {ω | X n ω = y} ⊆ (∅ : Set Ω) := by
      intro ω hω
      have hpreω : (n : ℕ∞) < hittingAfter X A 0 ω := by
        simpa [pre] using hω.1
      have hnotA :
          X n ω ∉ A :=
        notMem_of_lt_hittingAfter (u := X) (s := A) (n := 0) (ω := ω) (k := n) hpreω (by simp)
      have hXn : X n ω = y := by
        simpa using hω.2
      exact False.elim (hnotA (hXn ▸ hyA))
    have hzero : μ (pre ∩ {ω | X n ω = y}) = 0 := by
      refine le_antisymm ?_ bot_le
      have hmono : μ (pre ∩ {ω | X n ω = y}) ≤ μ ∅ := measure_mono hsubset_empty
      simpa using hmono
    exact (not_lt_of_ge (by simpa [μ, pre] using hzero)) hy
  have hsubset :
      pre ∩ {ω | X n ω = y} ⊆
        {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} := by
    intro ω hω
    have hEq :
        stoppedProcess X (hittingAfter X A 0) n ω = X n ω := by
      rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_comm]
      exact stoppedValue_min_const_eq_time_on_preHit (Y := X) (τ := hittingAfter X A 0) n hω.1
    have hXn : X n ω = y := by
      simpa using hω.2
    simpa [hEq] using hXn
  refine ⟨hyA, ?_⟩
  exact lt_of_lt_of_le hy (measure_mono hsubset)

include p P X in
/-- If every positive one-step successor of `y` has value at most
`f y`, then any successor reached with positive transition mass must actually have value `f y`. -/
private theorem valueEq_of_positiveTransition_fromLocalMaximum
    {y w : E}
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f) (hyA : y ∉ A)
    (hymax : ∀ ⦃t : E⦄, 0 < (discreteMatrixKernel p) y ({t} : Set E) → f t ≤ f y)
    (hyw : 0 < (discreteMatrixKernel p) y ({w} : Set E)) :
    f w = f y := by
  let hp : IsStochasticMatrix p :=
    stochasticMatrix_of_realization (p := p) (P := P) (X := X)
  have hrow : IsProbabilityMeasure (discreteMatrixKernel p y) :=
    (discreteMatrixKernel_isMarkovKernel p hp).isProbabilityMeasure y
  have hfinite : IsFiniteMeasure (discreteMatrixKernel p y) :=
    ⟨by rw [hrow.measure_univ]; exact ENNReal.one_lt_top⟩
  rcases hf hyA with ⟨hfInt, hharmonic⟩
  let g : E → ℝ := fun z ↦ f y - f z
  have hconstInt : Integrable (fun _ : E ↦ f y) (discreteMatrixKernel p y) :=
    integrable_const_iff.2 (Or.inr hfinite)
  have hgInt : Integrable g (discreteMatrixKernel p y) := by
    -- Proof comment: the gap function `g = f y - f` is integrable because both summands are.
    exact hconstInt.sub hfInt
  have hgNormSummable : Summable (fun z : E ↦ (p y z).toReal * ‖g z‖) := by
    -- Proof comment: on a discrete row measure, integrability is exactly absolute summability of
    -- the weighted singleton values.
    simpa [g, discreteMatrixKernel_apply] using hgInt.summable_of_dirac
  have hgSummable : Summable (fun z : E ↦ (p y z).toReal * g z) := by
    have hnorm : Summable (fun z : E ↦ ‖(p y z).toReal * g z‖) := by
      simpa [Real.norm_eq_abs, g, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        hgNormSummable
    exact hnorm.of_norm
  have hgap_tsum : ∑' z : E, (p y z).toReal * g z = 0 := by
    have hgap_int : ∫ z, g z ∂discreteMatrixKernel p y = 0 := by
      have hconst :
          ∫ z, (fun _ : E ↦ f y) z ∂discreteMatrixKernel p y = f y := by
        calc
          ∫ z, (fun _ : E ↦ f y) z ∂discreteMatrixKernel p y
              = ((discreteMatrixKernel p y).real Set.univ) * f y := by
                  simp [smul_eq_mul]
          _ = (((discreteMatrixKernel p) y) Set.univ).toReal * f y := by
                simp [MeasureTheory.Measure.real_def]
          _ = f y := by
                rw [hrow.measure_univ, ENNReal.toReal_one]
                ring
      -- Proof comment: harmonicity at `y` makes the average gap `f y - f z` vanish.
      calc
        ∫ z, g z ∂discreteMatrixKernel p y
            = ∫ z, ((fun _ : E ↦ f y) z - f z) ∂discreteMatrixKernel p y := by
                rfl
        _ = (∫ z, (fun _ : E ↦ f y) z ∂discreteMatrixKernel p y) -
              ∫ z, f z ∂discreteMatrixKernel p y := by
                rw [integral_sub hconstInt hfInt]
        _ = f y - f y := by
              rw [hconst, hharmonic]
        _ = 0 := by ring
    rw [integral_discreteMatrixKernel_eq_tsum p hp g y hgNormSummable] at hgap_int
    simpa [g] using hgap_int
  have hterm_nonneg : ∀ z : E, 0 ≤ (p y z).toReal * g z := by
    intro z
    by_cases hz : 0 < (discreteMatrixKernel p) y ({z} : Set E)
    · -- Proof comment: on positive singleton atoms, the local-maximum hypothesis bounds `f z`
      -- above by `f y`, so the weighted gap is nonnegative.
      exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hymax hz))
    · -- Proof comment: if the singleton mass is zero, the corresponding weighted term vanishes.
      have hpz_zero : p y z = 0 := by
        have hzero : (discreteMatrixKernel p) y ({z} : Set E) = 0 := by
          exact le_antisymm (le_of_not_gt hz) bot_le
        rw [discreteMatrixKernel_apply_singleton] at hzero
        exact hzero
      simp [g, hpz_zero]
  have hy_not_lt : ¬ f w < f y := by
    intro hlt
    have hpyw_pos : 0 < (p y w).toReal := by
      have hrow_pos : 0 < (((discreteMatrixKernel p) y) ({w} : Set E)).toReal := by
        exact ENNReal.toReal_pos hyw.ne' (@measure_ne_top E _ _ hfinite _)
      rw [discreteMatrixKernel_apply_singleton] at hrow_pos
      exact hrow_pos
    have hterm_pos : 0 < (p y w).toReal * g w := by
      -- Proof comment: a strict drop at a positive atom would create a strictly positive gap term.
      exact mul_pos hpyw_pos (sub_pos.mpr hlt)
    have hterm_le :
        (p y w).toReal * g w ≤ ∑' z : E, (p y z).toReal * g z := by
      simpa using hgSummable.sum_le_tsum ({w} : Finset E) (fun z _ ↦ hterm_nonneg z)
    have hsum_pos : 0 < ∑' z : E, (p y z).toReal * g z :=
      lt_of_lt_of_le hterm_pos hterm_le
    rw [hgap_tsum] at hsum_pos
    exact lt_irrefl _ hsum_pos
  exact le_antisymm (hymax hyw) (not_lt.mp hy_not_lt)

include p in
/-- The singleton mass of the pre-hit current law at time `n` is exactly
the pre-hit current-state event mass. -/
private theorem preHitCurrentLaw_apply_singleton
    (n : ℕ) (x₀ y : E) :
    (((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))
        ({y} : Set E) =
      (P x₀ : Measure Ω)
        ({ω | (n : ℕ∞) < hittingAfter X A 0 ω} ∩ {ω | X n ω = y}) := by
  let pre : Set Ω := {ω | (n : ℕ∞) < hittingAfter X A 0 ω}
  have hpre_meas : MeasurableSet pre := by
    -- Proof comment: the pre-hit slice is a stopping-time event, hence measurable.
    exact (hittingAfter_zero_isStoppingTime (p := p) (P := P) (X := X) A).measurableSet_gt n |>.1
  let hReal :
      IsMarkovProcessRealization (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  -- Proof comment: expand the pushforward of the restricted law and rewrite the preimage of the
  -- singleton `{y}` as the current-state event `{X n = y}`.
  rw [Measure.map_apply (hReal.measurable_process n) (measurableSet_singleton y)]
  have hset : X n ⁻¹' ({y} : Set E) = {ω | X n ω = y} := by
    ext ω
    simp
  simpa only [Set.inter_comm, hset] using
    (Measure.restrict_apply
      (μ := (P x₀ : Measure Ω))
      (s := pre)
      (t := X n ⁻¹' ({y} : Set E))
      ((hReal.measurable_process n) (measurableSet_singleton y)))

include p P X in
/-- A support point of the restricted pre-hit current law already lies
outside `A`, belongs to `S_A(x₀)`, and has value `f x₀`. -/
private theorem preHitCurrentLawSupportPointData
    [TopologicalSpace E] [DiscreteTopology E] [BorelSpace E]
    {n : ℕ} (ih :
      ∀ ⦃y : E⦄,
        0 <
          (P x₀ : Measure Ω)
            {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} →
        f y = f x₀)
    {y : E}
    (hySupport :
      y ∈
        ((((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))).support) :
    y ∉ A ∧ y ∈ S_A P X A x₀ ∧ f y = f x₀ := by
  let ν : Measure E :=
    (((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))
  have hy_singleton_pos : 0 < ν ({y} : Set E) := by
    have hy_support_forall := (Measure.mem_support_iff_forall y).mp hySupport
    have hy_singleton_nhds : ({y} : Set E) ∈ nhds y := by
      simp
    -- Proof comment: in the discrete topology, the singleton `{y}` is an open neighborhood, so a
    -- support point must assign it positive mass.
    exact hy_support_forall ({y} : Set E) hy_singleton_nhds
  have hy_pre_atom :
      0 <
        (P x₀ : Measure Ω)
          ({ω | (n : ℕ∞) < hittingAfter X A 0 ω} ∩ {ω | X n ω = y}) := by
    have hy_singleton_pos' := hy_singleton_pos
    rw [preHitCurrentLaw_apply_singleton (p := p) (P := P) (X := X) (A := A) n x₀ y] at hy_singleton_pos'
    exact hy_singleton_pos'
  obtain ⟨hyA, hy_trunc_atom⟩ :=
    preHitStateAtom_yieldsTruncAtom (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) n hy_pre_atom
  have hyS :
      y ∈ S_A P X A x₀ :=
    mem_S_A_of_truncatedStoppedValueEvent
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) n hy_trunc_atom
  -- Proof comment: the induction hypothesis now upgrades the positive truncation atom to the
  -- maximal-value identity `f y = f x₀`.
  exact ⟨hyA, hyS, ih hy_trunc_atom⟩

include p P X in
/-- Once a pre-hit current state `y` already has value `f x₀`, its
whole one-step row is almost surely supported on the level set `{f = f x₀}`. -/
private theorem kernelRowAeEqFx0OfStateData
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀))
    {y : E}
    (hyA : y ∉ A) (hyS : y ∈ S_A P X A x₀) (hfy : f y = f x₀) :
    ∀ᵐ w ∂(discreteMatrixKernel p y), f w = f x₀ := by
  let hp : IsStochasticMatrix p :=
    stochasticMatrix_of_realization (p := p) (P := P) (X := X)
  let q : PMF E := ⟨fun t : E ↦ p y t, ENNReal.summable.hasSum_iff.2 (hp y)⟩
  have hrow_eq : discreteMatrixKernel p y = q.toMeasure := by
    -- Proof comment: package the discrete row as a PMF once, then do all support reasoning on the
    -- PMF side.
    ext s hs
    rw [discreteMatrixKernel_apply, Measure.sum_apply _ hs]
    change ∑' i : E, (p y i • Measure.dirac i) s = q.toMeasure s
    calc
      ∑' i : E, (p y i • Measure.dirac i) s
          = ∑' i : E, s.indicator (fun t : E ↦ p y t) i := by
              refine tsum_congr fun i ↦ ?_
              by_cases hi : i ∈ s <;> simp [Measure.smul_apply, hi]
      _ = q.toMeasure s := by
          exact (q.toMeasure_apply hs).symm
  have hbad_support_empty : ({w : E | f w ≠ f x₀} ∩ q.support) = ∅ := by
    ext t
    constructor
    · intro ht
      have hyt_pos : 0 < (discreteMatrixKernel p) y ({t} : Set E) := by
        have hqt_pos : 0 < q t := (q.apply_pos_iff t).2 ht.2
        have hqtm_pos : 0 < q.toMeasure ({t} : Set E) := by
          rw [q.toMeasure_apply_singleton t (measurableSet_singleton t)]
          exact hqt_pos
        simpa [hrow_eq] using hqtm_pos
      have hlocal_max : ∀ ⦃u : E⦄, 0 < (discreteMatrixKernel p) y ({u} : Set E) → f u ≤ f y := by
        intro u hu
        have huS :
            u ∈ S_A P X A x₀ :=
          mem_S_A_of_positiveTransition
            (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) hyA hyS hu
        have hu_le : f u ≤ f x₀ := hmax.2 ⟨u, huS, rfl⟩
        simpa [hfy] using hu_le
      have hft_eq_fy : f t = f y :=
        valueEq_of_positiveTransition_fromLocalMaximum
          (p := p) (P := P) (X := X) (A := A) (f := f) hf hyA hlocal_max hyt_pos
      have hft_eq_fx0 : f t = f x₀ := hft_eq_fy.trans hfy
      exact False.elim (ht.1 hft_eq_fx0)
    · simp
  rw [ae_iff]
  calc
    (discreteMatrixKernel p y) {w : E | ¬ f w = f x₀}
        = q.toMeasure {w : E | f w ≠ f x₀} := by
            simpa [hrow_eq]
    _ = q.toMeasure ({w : E | f w ≠ f x₀} ∩ q.support) := by
          symm
          exact q.toMeasure_apply_inter_support MeasurableSet.of_discrete
    _ = 0 := by simp [hbad_support_empty]

include p P X in
/-- A positive atom of the restricted pre-hit current law already gives
the one-step almost-sure level-set identity at that state. -/
private theorem kernelRowAeEqFx0_of_positivePreHitCurrentAtom
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀))
    {n : ℕ}
    (ih :
      ∀ ⦃y : E⦄,
        0 <
          (P x₀ : Measure Ω)
            {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} →
        f y = f x₀)
    {y : E}
    (hy :
      0 <
        ((((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n)))
          ({y} : Set E)) :
    ∀ᵐ w ∂(discreteMatrixKernel p y), f w = f x₀ := by
  have hy_pre_atom :
      0 <
        (P x₀ : Measure Ω)
          ({ω | (n : ℕ∞) < hittingAfter X A 0 ω} ∩ {ω | X n ω = y}) := by
    -- Proof comment: rewrite the singleton atom of the pushed-forward current law back to the
    -- corresponding path event at time `n`.
    rw [preHitCurrentLaw_apply_singleton (p := p) (P := P) (X := X) (A := A) n x₀ y] at hy
    exact hy
  obtain ⟨hyA, hy_trunc_atom⟩ :=
    preHitStateAtom_yieldsTruncAtom
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) n hy_pre_atom
  have hyS :
      y ∈ S_A P X A x₀ :=
    mem_S_A_of_truncatedStoppedValueEvent
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) n hy_trunc_atom
  have hfy : f y = f x₀ := ih hy_trunc_atom
  -- Proof comment: the positive pre-hit atom now supplies exactly the state data needed by the
  -- one-step row lemma.
  exact
    kernelRowAeEqFx0OfStateData
      (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hmax hyA hyS hfy

include p in
/-- If every singleton in `A` has zero `n`-step mass from `x`, then the
whole `n`-step law of `A` vanishes. -/
private theorem kernelPow_apply_eq_zero_of_singleton_zero
    (n : ℕ) (x : E) {A : Set E}
    (hA : ∀ y ∈ A, ((discreteMatrixKernel p ^ n) x) ({y} : Set E) = 0) :
    ((discreteMatrixKernel p ^ n) x) A = 0 := by
  induction n generalizing x with
  | zero =>
      by_cases hxA : x ∈ A
      · have hx_zero : ((discreteMatrixKernel p ^ 0) x) ({x} : Set E) = 0 := hA x hxA
        have hx_one : ((discreteMatrixKernel p ^ 0) x) ({x} : Set E) = 1 := by
          change (Measure.dirac x) ({x} : Set E) = 1
          rw [Measure.dirac_apply' _ (measurableSet_singleton x)]
          simp
        exact False.elim (zero_ne_one (hx_zero.symm.trans hx_one))
      · -- Proof comment: at time `0` the law is the Dirac mass at `x`, so avoiding `x` already
        -- forces the whole set mass to vanish.
        change (Measure.dirac x) A = 0
        rw [Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet _)]
        simp [hxA]
  | succ n ih =>
      rw [show n + 1 = 1 + n by simp [Nat.add_comm]]
      rw [Kernel.pow_add_apply_eq_lintegral (discreteMatrixKernel p) 1 n x
        (DiscreteMeasurableSpace.forall_measurableSet _)]
      rw [pow_one, discreteMatrixKernel_apply, lintegral_sum_measure]
      refine ENNReal.tsum_eq_zero.mpr ?_
      intro y
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      by_cases hxy : p x y = 0
      · simp [hxy]
      · have hyA :
            ∀ z ∈ A, ((discreteMatrixKernel p ^ n) y) ({z} : Set E) = 0 := by
          intro z hzA
          by_contra hzy
          have hxy_pos : 0 < ((discreteMatrixKernel p ^ 1) x) ({y} : Set E) := by
            refine bot_lt_iff_ne_bot.mpr ?_
            rw [pow_one, discreteMatrixKernel_apply_singleton]
            exact hxy
          have hzy_pos : 0 < ((discreteMatrixKernel p ^ n) y) ({z} : Set E) :=
            bot_lt_iff_ne_bot.mpr hzy
          have hcomp :
              0 < ((discreteMatrixKernel p ^ (1 + n)) x) ({z} : Set E) :=
            by
              rw [Nat.add_comm, Kernel.pow_add]
              exact compSingletonMass_pos_of_posSingletonMass hxy_pos hzy_pos
          have hz_zero :
              ((discreteMatrixKernel p ^ (Nat.succ n)) x) ({z} : Set E) = 0 :=
            hA z hzA
          exact hcomp.ne' (by simpa [Nat.add_comm] using hz_zero)
        have hy_zero : ((discreteMatrixKernel p ^ n) y) A = 0 :=
          ih y hyA
        -- Proof comment: any positive first step from `x` to `y` would transport positive
        -- `n`-step mass from `y` into `A`, so only rows with zero contribution remain.
        simp [hxy, hy_zero]

include p P X in
/-- The restricted pre-hit current law is almost surely supported on
states whose one-step rows stay on the level set `{f = f x₀}`. -/
private theorem aeKernelRowEqFx0OfRestrictedPreHitCurrentLaw
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀))
    {n : ℕ}
    (ih :
      ∀ ⦃y : E⦄,
        0 <
          (P x₀ : Measure Ω)
            {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} →
        f y = f x₀) :
    ∀ᵐ y
        ∂((((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))),
      ∀ᵐ w ∂(discreteMatrixKernel p y), f w = f x₀ := by
  let μ : Measure Ω := (P x₀ : Measure Ω)
  let pre : Set Ω := {ω | (n : ℕ∞) < hittingAfter X A 0 ω}
  let ν : Measure E := ((μ.restrict pre).map (X n))
  let μn : Measure E := μ.map (X n)
  let support : Set E := {y : E | ((discreteMatrixKernel p ^ n) x₀) ({y} : Set E) ≠ 0}
  let bad : Set E := {y : E | ¬ ∀ᵐ w ∂(discreteMatrixKernel p y), f w = f x₀}
  have hν_le : ν ≤ μn := by
    -- Proof comment: restricting the path law before pushing forward can only decrease the
    -- resulting current-state law.
    simpa [ν, μn, μ] using
      (Measure.map_mono_of_aemeasurable
        (f := X n)
        (μ := μ.restrict pre)
        (ν := μ)
        Measure.restrict_le_self
        ((inferInstance : IsMarkovProcessRealization
          (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X).measurable_process n).aemeasurable)
  have hμn_eq :
      μn = ((discreteMatrixKernel p ^ n) x₀) := by
    simpa [μn, μ] using
      ((inferInstance : IsMarkovProcessRealization
        (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X).transition_eq x₀ n)
  have hsupport_countable : support.Countable := by
    let row : Measure E := ((discreteMatrixKernel p ^ n) x₀)
    have hReal : IsMarkovProcessRealization
        (fun m : ℕ ↦ discreteMatrixKernel p ^ m) P X := inferInstance
    have hiUnion_singletons : (⋃ y : E, ({y} : Set E)) = Set.univ := by
      ext y
      simp
    have hrow_ne_top_iUnion : row (⋃ y : E, ({y} : Set E)) ≠ ⊤ := by
      have hrow_univ : row Set.univ = 1 := by
        simpa [row] using
          ((hReal.semigroup.isMarkovKernel n).isProbabilityMeasure x₀).measure_univ
      simpa [hiUnion_singletons, hrow_univ]
    have hcount :
        {y : E | 0 < row ({y} : Set E)}.Countable :=
      Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top row
        (As_mble := fun y : E ↦ MeasurableSet.singleton y)
        (As_disj := fun y z hyz ↦ Set.disjoint_singleton.2 hyz)
        hrow_ne_top_iUnion
    refine hcount.mono ?_
    intro y hy
    dsimp [support, row] at hy ⊢
    exact bot_lt_iff_ne_bot.mpr hy
  have hsupport_compl_zero :
      ν (supportᶜ) = 0 := by
    have hrow_support_compl_zero :
        ((discreteMatrixKernel p ^ n) x₀) (supportᶜ) = 0 := by
      refine kernelPow_apply_eq_zero_of_singleton_zero (p := p) n x₀ ?_
      intro y hy
      simpa [support] using hy
    have hν_le_row :
        ν ≤ ((discreteMatrixKernel p ^ n) x₀) := by
      simpa [hμn_eq] using hν_le
    exact le_antisymm (by simpa [hrow_support_compl_zero] using hν_le_row supportᶜ) bot_le
  have hbad_support_zero :
      ν (bad ∩ support) = 0 := by
    have hcount : (bad ∩ support).Countable :=
      hsupport_countable.mono Set.inter_subset_right
    rw [MeasureTheory.measure_null_iff_singleton hcount]
    intro y hy
    by_cases hy_pos : 0 < ν ({y} : Set E)
    · have hyrow :
        ∀ᵐ w ∂(discreteMatrixKernel p y), f w = f x₀ :=
          kernelRowAeEqFx0_of_positivePreHitCurrentAtom
            (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hmax ih hy_pos
      exact False.elim (hy.1 hyrow)
    · exact le_antisymm (le_of_not_gt hy_pos) bot_le
  have hbad_off_support_zero :
      ν (bad ∩ supportᶜ) = 0 := by
    exact measure_mono_null Set.inter_subset_right hsupport_compl_zero
  rw [ae_iff]
  change ν bad = 0
  refine le_antisymm ?_ bot_le
  -- Proof comment: split the bad set into its part on the countable law support and the
  -- off-support remainder, both of which are null for `ν`.
  have hsplit : bad = (bad ∩ support) ∪ (bad ∩ supportᶜ) := by
    ext y
    by_cases hy : y ∈ support <;> simp [hy]
  have hbad_le :
      ν bad ≤ ν (bad ∩ support) + ν (bad ∩ supportᶜ) := by
    calc
      ν bad = ν ((bad ∩ support) ∪ (bad ∩ supportᶜ)) := congrArg ν hsplit
      _ ≤ ν (bad ∩ support) + ν (bad ∩ supportᶜ) := measure_union_le _ _
  exact le_trans hbad_le (by rw [hbad_support_zero, hbad_off_support_zero, zero_add])

include p P X in
/-- The composed one-step law from the restricted pre-hit current slice
assigns zero mass to the bad set `{w | f w ≠ f x₀}`. -/
private theorem restrictedPreHitNextLaw_badSet_zero
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀))
    {n : ℕ}
    (ih :
    ∀ ⦃y : E⦄,
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} →
      f y = f x₀) :
    ((discreteMatrixKernel p) ∘ₘ
      (((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n)))
        ({w : E | f w ≠ f x₀}) = 0 := by
  let ν : Measure E :=
    (((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))
  let bad : Set E := {w : E | f w ≠ f x₀}
  have hbad_meas : MeasurableSet bad := MeasurableSet.of_discrete
  have hzero_row :
      ∀ᵐ y ∂ν, (discreteMatrixKernel p y) bad = 0 := by
    -- Proof comment: on almost every pre-hit current state, the whole one-step row already lives
    -- on the level set `{f = f x₀}`.
    filter_upwards
      [aeKernelRowEqFx0OfRestrictedPreHitCurrentLaw
        (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hmax ih] with y hy
    rw [ae_iff] at hy
    simpa [bad] using hy
  -- Proof comment: rewrite the composed law as the integral of row masses and collapse the
  -- integrand to zero almost everywhere.
  rw [Measure.bind_apply hbad_meas (Kernel.aemeasurable _)]
  calc
    ∫⁻ a, (discreteMatrixKernel p a) bad ∂ν = ∫⁻ a, 0 ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hzero_row] with a ha
      simpa [discreteMatrixKernel_apply] using ha
    _ = 0 := by simp

include p P X in
/-- The one-step law from the pre-hit current slice is almost surely
supported on states with value `f x₀`. -/
private theorem ae_eq_fx0_of_restrictedPreHitNextLaw
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀))
    {n : ℕ}
    (ih :
      ∀ ⦃y : E⦄,
        0 <
          (P x₀ : Measure Ω)
            {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} →
        f y = f x₀) :
    ∀ᵐ w
        ∂((discreteMatrixKernel p) ∘ₘ
          (((P x₀ : Measure Ω).restrict {ω | (n : ℕ∞) < hittingAfter X A 0 ω}).map (X n))),
      f w = f x₀ := by
  -- Proof comment: `ae_iff` turns the desired almost-everywhere equality into the vanishing of
  -- the bad set `{w | f w ≠ f x₀}` for the composed next-law.
  rw [ae_iff]
  simpa using
    restrictedPreHitNextLaw_badSet_zero
      (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hmax ih

include p P X in
/-- Every positive atom of a deterministic truncation of the chain
stopped on `A` already has the maximal value `f x₀`. -/
private theorem eq_of_positiveAtom_truncatedStoppedValue
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f) (hx₀ : x₀ ∉ A)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀)) :
    ∀ ⦃n : ℕ⦄ ⦃z : E⦄,
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = z} →
      f z = f x₀ := by
  intro n
  induction n with
  | zero =>
      intro z hz
      have hzero_event :
          {ω | stoppedProcess X (hittingAfter X A 0) 0 ω = z} =
            X 0 ⁻¹' ({z} : Set E) := by
        ext ω
        change stoppedProcess X (hittingAfter X A 0) 0 ω = z ↔ X 0 ω = z
        rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue,
          min_comm _ (hittingAfter X A 0 ω)]
        change X (min (hittingAfter X A 0 ω) (0 : ℕ∞)).untopA ω = z ↔ X 0 ω = z
        have hmin : min (hittingAfter X A 0 ω) (0 : ℕ∞) = 0 := by
          exact min_eq_right bot_le
        have hidx : (min (hittingAfter X A 0 ω) (0 : ℕ∞)).untopA = 0 := by
          rw [hmin]
          rfl
        rw [hidx]
      have hpos_state : 0 < (P x₀ : Measure Ω) (X 0 ⁻¹' ({z} : Set E)) := by
        simpa [hzero_event] using hz
      have hpos_dirac : 0 < (Measure.dirac x₀) ({z} : Set E) := by
        calc
          0 < (P x₀ : Measure Ω) (X 0 ⁻¹' ({z} : Set E)) := hpos_state
          _ = ((P x₀ : Measure Ω).map (X 0)) ({z} : Set E) := by
                symm
                simpa using
                  (Measure.map_apply
                    ((inferInstance : IsMarkovProcessRealization
                      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).measurable_process 0)
                    (measurableSet_singleton z))
          _ = (Measure.dirac x₀) ({z} : Set E) := by
                simpa using
                  congrArg (fun ν : Measure E ↦ ν ({z} : Set E))
                    ((inferInstance : IsMarkovProcessRealization
                      (fun n : ℕ ↦ discreteMatrixKernel p ^ n) P X).initial_eq x₀)
      have hz_eq : z = x₀ := by
        by_cases hzx : z = x₀
        · exact hzx
        · have hzero : (Measure.dirac x₀) ({z} : Set E) = 0 := by
            have hzx' : x₀ ≠ z := by
              exact fun hx => hzx hx.symm
            simp [hzx']
          exact False.elim ((not_lt_of_ge (by simpa [hzero])) hpos_dirac)
      simpa [hz_eq]
  | succ n ih =>
      intro z hz
      let μ : Measure Ω := (P x₀ : Measure Ω)
      let event : Set Ω :=
        {ω | stoppedProcess X (hittingAfter X A 0) (n + 1) ω = z}
      let post : Set Ω := {ω | hittingAfter X A 0 ω ≤ n}
      let pre : Set Ω := {ω | (n : ℕ∞) < hittingAfter X A 0 ω}
      have hτ_stop :
          IsStoppingTime (processFiltration X) (hittingAfter X A 0) :=
        hittingAfter_zero_isStoppingTime (p := p) (P := P) (X := X) A
      have hpost_meas : MeasurableSet post := by
        simpa [post] using hτ_stop.measurableSpace_le _ (hτ_stop.measurableSet_le' n)
      have hpre_fil : MeasurableSet[processFiltration X n] pre :=
        hτ_stop.measurableSet_gt n
      have hpre_meas : MeasurableSet pre := hpre_fil.1
      have hsplit :
          event = (event ∩ post) ∪ (event ∩ pre) := by
        ext ω
        constructor
        · intro hEvent
          by_cases hω : hittingAfter X A 0 ω ≤ n
          · exact Or.inl ⟨hEvent, by simpa [post] using hω⟩
          · exact Or.inr ⟨hEvent, lt_of_not_ge hω⟩
        · intro hω
          rcases hω with hω | hω
          · exact hω.1
          · exact hω.1
      have hnot_both_zero :
          ¬ (μ (event ∩ post) = 0 ∧ μ (event ∩ pre) = 0) := by
        intro hzero
        have hzero_union : μ ((event ∩ post) ∪ (event ∩ pre)) = 0 := by
          refine le_antisymm ?_ bot_le
          calc
            μ ((event ∩ post) ∪ (event ∩ pre))
                ≤ μ (event ∩ post) + μ (event ∩ pre) := measure_union_le _ _
            _ = 0 := by rw [hzero.1, hzero.2, zero_add]
        have hzero_event : μ event = 0 := by
          rw [hsplit]
          exact hzero_union
        exact (not_lt_of_ge (by simpa [μ, event] using hzero_event)) hz
      have hbranch :
          0 < μ (event ∩ post) ∨ 0 < μ (event ∩ pre) := by
        by_cases hpost_pos : 0 < μ (event ∩ post)
        · exact Or.inl hpost_pos
        · by_cases hpre_pos : 0 < μ (event ∩ pre)
          · exact Or.inr hpre_pos
          · exfalso
            exact hnot_both_zero
              ⟨le_antisymm (le_of_not_gt hpost_pos) bot_le,
                le_antisymm (le_of_not_gt hpre_pos) bot_le⟩
      rcases hbranch with hpost_pos | hpre_pos
      · have hpost_subset :
            event ∩ post ⊆
              {ω | stoppedProcess X (hittingAfter X A 0) n ω = z} := by
          intro ω hω
          have hEq :
              stoppedProcess X (hittingAfter X A 0) (n + 1) ω =
                stoppedProcess X (hittingAfter X A 0) n ω :=
            truncatedStoppedValueOnA_succ_eqOn_postHit
              (X := X) (A := A) n hω.2
          have hEvent :
              stoppedProcess X (hittingAfter X A 0) (n + 1) ω = z := by
            simpa [event] using hω.1
          rw [hEq] at hEvent
          exact hEvent
        exact ih (z := z) <| lt_of_lt_of_le hpost_pos (measure_mono hpost_subset)
      · have hpre_subset :
            event ∩ pre ⊆ pre ∩ {ω | X (n + 1) ω = z} := by
          intro ω hω
          have hEq :
              stoppedProcess X (hittingAfter X A 0) (n + 1) ω = X (n + 1) ω := by
              rw [stoppedProcess_eq_stoppedValue_apply, stoppedValue, min_comm]
              exact stoppedValue_min_const_succ_eq_time_on_preHit (Y := X) (τ := hittingAfter X A 0) n hω.2
          have hEvent :
              stoppedProcess X (hittingAfter X A 0) (n + 1) ω = z := by
            simpa [event] using hω.1
          refine ⟨hω.2, ?_⟩
          rw [hEq] at hEvent
          exact hEvent
        have hnext_state_pos : 0 < μ (pre ∩ {ω | X (n + 1) ω = z}) := by
          exact lt_of_lt_of_le hpre_pos (measure_mono hpre_subset)
        let ν : Measure E := ((μ.restrict pre).map (X (n + 1)))
        have hν_singleton :
            0 < ν ({z} : Set E) := by
          rw [Measure.map_apply
            ((inferInstance : IsMarkovProcessRealization
              (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X).measurable_process (n + 1))
            (measurableSet_singleton z)]
          have hrestrict :
              (μ.restrict pre) (X (n + 1) ⁻¹' ({z} : Set E)) =
                μ (pre ∩ {ω | X (n + 1) ω = z}) := by
            rw [Measure.restrict_apply
              (μ := μ)
              (s := pre)
              (t := X (n + 1) ⁻¹' ({z} : Set E))
              (((inferInstance : IsMarkovProcessRealization
                (fun k : ℕ ↦ discreteMatrixKernel p ^ k) P X).measurable_process (n + 1))
                (measurableSet_singleton z))]
            change μ ({ω | X (n + 1) ω = z} ∩ pre) =
              μ (pre ∩ {ω | X (n + 1) ω = z})
            rw [Set.inter_comm]
          rw [hrestrict]
          exact hnext_state_pos
        have hν_comp :
            ν =
              (discreteMatrixKernel p) ∘ₘ (((μ.restrict pre).map (X n))) := by
          simpa [ν, μ] using
            restrictMap_succ_eq_discreteKernelComp_local
              (P := P) (X := X) (p := p) x₀ n hpre_fil
        have hae :
            ∀ᵐ w ∂ν, f w = f x₀ := by
          rw [hν_comp]
          exact ae_eq_fx0_of_restrictedPreHitNextLaw
            (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hmax ih
        rw [ae_iff] at hae
        by_contra hne
        have hsingleton_mono :
            ν ({z} : Set E) ≤ ν {w : E | f w ≠ f x₀} := by
          refine measure_mono ?_
          intro w hw
          have hwz : w = z := by
            simpa using hw
          rw [hwz]
          exact hne
        have hν_zero : ν ({z} : Set E) = 0 := by
          exact le_antisymm (le_trans hsingleton_mono (by simpa using hae)) bot_le
        exact (not_lt_of_ge (by simpa [hν_zero])) hν_singleton

/-- A function harmonic outside `A` for the full transition rows is constant on the
positive first-hit set from `x₀ ∉ A` if `f x₀` is greatest on that set. The set can include
states in `A` reached at the first entrance. -/
public theorem harmonicOn_compl_eq_on_S_A_of_isGreatest
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f) (hx₀ : x₀ ∉ A)
    (hmax : IsGreatest (f '' S_A P X A x₀) (f x₀)) :
    ∀ ⦃y : E⦄, y ∈ S_A P X A x₀ → f y = f x₀ := by
  intro y hy
  obtain ⟨n, hslice_pos⟩ :=
    existsPosMeasureExactFirstHitSliceOfMemSA
      (p := p) (P := P) (X := X) (A := A) (x₀ := x₀) hy
  have hy_atom :
      0 <
        (P x₀ : Measure Ω)
          {ω | stoppedProcess X (hittingAfter X A 0) n ω = y} := by
    -- Proof comment: the exact first-hit slice survives as a positive atom of the stopped-on-`A`
    -- deterministic truncation.
    refine lt_of_lt_of_le hslice_pos ?_
    exact measure_mono <|
      exactFirstHitSlice_subset_truncatedStoppedValueEq
        (p := p) (X := X) (A := A) n y
  -- Proof comment: once the closing positive-atom lemma is available, the main theorem is the
  -- exact-slice front end followed by the stopped-on-`A` atom argument.
  exact eq_of_positiveAtom_truncatedStoppedValue
    (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hx₀ hmax hy_atom

/-- If every ordered pair of states outside `A` has positive first-hit probability, a
function harmonic outside `A` for the full transition rows is constant there whenever it
attains its global greatest value at a state outside `A`. -/
public theorem harmonicOn_compl_eq_on_compl_of_F_A_pos_of_isGreatest
    (hf : IsHarmonicOutside (discreteMatrixKernel p) A f)
    (hFA : ∀ ⦃x y : E⦄, x ∉ A → y ∉ A → 0 < F_A P X A x y)
    (hx₀ : x₀ ∉ A) (hmax : IsGreatest (Set.range f) (f x₀)) :
    ∀ ⦃y : E⦄, y ∉ A → f x₀ = f y := by
  intro y hy
  have hyS : y ∈ S_A P X A x₀ := by
    rw [mem_S_A_iff]
    exact hFA hx₀ hy
  have hmaxS : IsGreatest (f '' S_A P X A x₀) (f x₀) :=
    isGreatest_image_S_A_of_isGreatest_range
      (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hmax
  -- Proof comment: once `y` is known to lie in `S_A(x₀)`, part (i) applies directly.
  symm
  exact harmonicOn_compl_eq_on_S_A_of_isGreatest
    (p := p) (P := P) (X := X) (A := A) (f := f) (x₀ := x₀) hf hx₀ hmaxS hyS

end MatrixMaximumPrinciple

end ProbabilityTheory
