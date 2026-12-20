/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import ReasLib.MeasureTheory.Measure.NullSets

/-!
# Local convergence in measure

Local convergence in measure and its Cauchy condition are tested on
restrictions to sets of finite measure. For a finite measure, local
convergence agrees with ordinary convergence in measure.

For measurable maps into a separable metric space on a σ-finite measure
space, local convergence holds exactly when every subsequence has a
further subsequence converging almost everywhere to the same limit.
Consequently, a sequence that converges locally in measure and fails
to converge almost everywhere to that limit rules out a topology on
measurable maps whose sequential convergence is almost-everywhere
convergence. On countable probability spaces, convergence in
probability already gives almost-everywhere convergence of the whole
sequence.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {β : Type v} [PseudoMetricSpace β]

/-- Continuous maps preserve convergence in measure on finite measure spaces.
No uniform continuity or bound on the range is needed. -/
theorem TendstoInMeasure.comp_continuous {E F : Type*} [PseudoEMetricSpace E]
    [PseudoEMetricSpace F] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → E} {g : Ω → E} {φ : E → F} (h : TendstoInMeasure μ f atTop g)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hφ : Continuous φ) :
    TendstoInMeasure μ (fun n x ↦ φ (f n x)) atTop (fun x ↦ φ (g x)) := by
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n ↦ hφ.comp_aestronglyMeasurable (hf n))).mpr fun ns hns ↦ ?_
  obtain ⟨ms, hms, hpoint⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms, hms, ?_⟩
  filter_upwards [hpoint] with x hx
  exact hφ.continuousAt.tendsto.comp hx

/-- Convergence in measure along a filter is preserved when the measure is replaced by a
dominated measure, since the measure of each deviation set can only decrease. -/
theorem TendstoInMeasure.mono_measure {ι E : Type*} [EDist E]
    {μ ν : Measure Ω} {f : ι → Ω → E} {l : Filter ι} {g : Ω → E}
    (h : TendstoInMeasure μ f l g) (h_le : ν ≤ μ) : TendstoInMeasure ν f l g := by
  unfold TendstoInMeasure at h ⊢
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ ↦ zero_le) (fun _ ↦ Measure.le_iff'.mp h_le _)

/-- A sequence `fₙ : Ω → β` converges to `f` in local `μ`-measure if it
converges in the canonical mathlib sense for every restricted finite measure `μ.restrict A` with
`μ A < ∞`. For a probability measure, this is convergence in probability. -/
abbrev TendstoInMeasureOnFiniteMeasureSets
    (μ : Measure Ω) (fSeq : ℕ → Ω → β) (f : Ω → β) : Prop :=
  ∀ A, μ A < ∞ → TendstoInMeasure (μ.restrict A) fSeq atTop f

/-- A sequence `fₙ : Ω → β` is Cauchy in local `μ`-measure if, on every restricted finite measure
`μ.restrict A`, the pairwise deviation measures tend to `0` along `atTop ×ˢ atTop`. -/
abbrev CauchyInMeasureOnFiniteMeasureSets
    (μ : Measure Ω) (fSeq : ℕ → Ω → β) : Prop :=
  ∀ A, μ A < ∞ →
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun p : ℕ × ℕ ↦
          (μ.restrict A) {ω | ε < dist (fSeq p.1 ω) (fSeq p.2 ω)})
        (atTop ×ˢ atTop) (𝓝 0)

/-- On a σ-finite measure space, if a sequence of functions into a metric space converges
in measure on every finite-measure restriction to both `f` and `g`, then `f` and `g`
agree almost everywhere for the original measure. -/
theorem ae_eq_of_tendstoInMeasureOnFiniteMeasureSets
    {E : Type v} [MetricSpace E]
    (μ : Measure Ω) [SigmaFinite μ] {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (hf : TendstoInMeasureOnFiniteMeasureSets μ fSeq f)
    (hg : TendstoInMeasureOnFiniteMeasureSets μ fSeq g) :
    f =ᵐ[μ] g := by
  -- Sigma-finiteness extends almost-everywhere equality on the finite-measure restrictions
  -- to the original measure. Uniqueness of the limit in measure gives equality on each restriction.
  change ∀ᵐ ω ∂μ, f ω = g ω
  refine ae_of_forall_measure_lt_top_ae_restrict (fun ω ↦ f ω = g ω) ?_
  intro s _hs hμs
  exact tendstoInMeasure_ae_unique (hf s hμs) (hg s hμs)

/-- The measurable-set formulation of local convergence in measure is recovered by replacing a set
with its measurable hull, since this does not change the restricted finite measure. -/
theorem tendstoInMeasureOnFiniteMeasureSets_iff_forall_measurable
    (μ : Measure Ω) {fSeq : ℕ → Ω → β} {f : Ω → β} :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f ↔
      ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) fSeq atTop f := by
  refine ⟨fun h A _hA hA_fin ↦ h A hA_fin, fun h A hA_fin ↦ ?_⟩
  simpa [Measure.restrict_toMeasurable hA_fin.ne] using
    h (toMeasurable μ A) (measurableSet_toMeasurable μ A)
      (by simpa [measure_toMeasurable] using hA_fin)

/-- If a sequence of `μ`-almost everywhere strongly measurable maps converges pointwise
`μ`-almost everywhere to `f`, then it converges to `f` in measure for every restriction
`μ.restrict A` with `μ A < ∞`. -/
theorem tendstoInMeasureOnFiniteMeasureSets_of_tendsto_ae
    [MeasurableSpace β] [BorelSpace β]
    (μ : Measure Ω) {fSeq : ℕ → Ω → β} {f : Ω → β}
    (h_meas : ∀ n, AEStronglyMeasurable (fSeq n) μ)
    (h_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f := by
  intro A hA_fin
  have h_fin : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA_fin.ne
  exact @tendstoInMeasure_of_tendsto_ae Ω β inferInstance (μ.restrict A) inferInstance fSeq f
    h_fin (fun n ↦ (h_meas n).restrict) (ae_restrict_of_ae h_ae)

/-- For a measurable sequence into a second-countable pseudometric space with its Borel
measurable space, the local Cauchy condition is equivalent to testing intersection measures
on measurable sets of finite measure. A measurable hull preserves the finite restriction. -/
theorem cauchyInMeasureOnFiniteMeasureSets_iff_measurable
    (μ : Measure Ω) {fSeq : ℕ → Ω → β}
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    (hSeq : ∀ n, Measurable (fSeq n)) :
    CauchyInMeasureOnFiniteMeasureSets μ fSeq ↔
      ∀ A, MeasurableSet A → μ A < ∞ →
        ∀ ε : ℝ, 0 < ε →
          Tendsto
            (fun p : ℕ × ℕ ↦
              μ (A ∩ {ω | ε < dist (fSeq p.1 ω) (fSeq p.2 ω)}))
            (atTop ×ˢ atTop) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro h A hA hA_fin ε hε
    simpa only [Measure.restrict_apply' hA, Set.inter_comm] using h A hA_fin ε hε
  · intro h A hA_fin ε hε
    have h_hull := measurableSet_toMeasurable μ A
    have h_fin : μ (toMeasurable μ A) < ∞ := by
      simpa only [measure_toMeasurable] using hA_fin
    rw [← Measure.restrict_toMeasurable hA_fin.ne]
    simpa only [Measure.restrict_apply' h_hull, Set.inter_comm] using h _ h_hull h_fin ε hε

/-- On a finite measure space, the local notion of convergence in `μ`-measure agrees
with mathlib's canonical `MeasureTheory.TendstoInMeasure`. -/
theorem tendstoInMeasureOnFiniteMeasureSets_iff_mathlib_tendstoInMeasure
    (μ : Measure Ω) [IsFiniteMeasure μ] {fSeq : ℕ → Ω → β} {f : Ω → β} :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f ↔
      TendstoInMeasure μ fSeq atTop f := by
  refine ⟨fun h ↦ ?_, fun h A _hA_fin ↦ h.mono_measure (Measure.restrict_le_self (s := A))⟩
  · simpa [TendstoInMeasureOnFiniteMeasureSets, Measure.restrict_univ] using
      h Set.univ (measure_lt_top μ Set.univ)

-- Restrict the convergence-in-measure statement to the singleton `{ω}`. The restricted
-- measure is `μ {ω} • Measure.dirac ω`, so every deviation set containing `ω` has restricted
-- measure `μ {ω}`. As the restricted deviation measures tend to zero, each positive
-- threshold eventually gives a deviation set that excludes `ω`.
/-- For a finite measure, convergence in measure implies pointwise convergence at every
point whose singleton has nonzero measure. -/
private theorem tendsto_at_of_tendstoInMeasure_of_singleton_ne_zero
    (μ : Measure Ω) [IsFiniteMeasure μ] {fSeq : ℕ → Ω → β} {f : Ω → β} {ω : Ω}
    (h_tendsto : TendstoInMeasure μ fSeq atTop f)
    (hω : μ {ω} ≠ 0) :
    Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  have h_restrict : TendstoInMeasure (μ.restrict {ω}) fSeq atTop f := by
    rw [tendstoInMeasure_iff_dist] at h_tendsto ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_tendsto ε hε)
      (fun _ ↦ zero_le) ?_
    intro n
    exact Measure.restrict_apply_le {ω} {x | ε ≤ dist (fSeq n x) (f x)}
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ((tendstoInMeasure_iff_dist.1 h_restrict) ε hε))
    (μ {ω} / 2) (ENNReal.half_pos hω)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hdist
  have hmem : ω ∈ {x | ε ≤ dist (fSeq n x) (f x)} := not_lt.mp hdist
  have hdirac :
      (Measure.dirac ω) {x | ε ≤ dist (fSeq n x) (f x)} = 1 :=
    Measure.dirac_apply_of_mem hmem
  have h_le : μ {ω} ≤ μ {ω} / 2 := by
    simpa only [Measure.restrict_singleton, Measure.smul_apply, hdirac, smul_eq_mul, mul_one]
      using hN n hn
  exact not_le_of_gt (ENNReal.half_lt_self hω (measure_ne_top μ {ω})) h_le

/-- On a countable probability space, convergence in probability of a sequence into a
pseudometric space implies almost-everywhere convergence of the whole sequence. -/
theorem TendstoInMeasure.tendsto_ae_of_countable
    [Countable Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fSeq : ℕ → Ω → β} {f : Ω → β}
    (h_tendsto : TendstoInMeasure P fSeq atTop f) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  -- Countability reduces the almost-everywhere claim to points of nonzero singleton mass.
  rw [ae_iff_of_countable]
  intro ω hω
  exact tendsto_at_of_tendstoInMeasure_of_singleton_ne_zero P h_tendsto hω

section

open Set

variable {E : Type v} [MetricSpace E]

/-- From local convergence in measure along an index map `ns`, one can extract a strictly
increasing further index map so that on the `n`th sigma-finite spanning set the measure of
deviations of size at least `1 / (n + 1)` is at most `2⁻ⁿ`. -/
private lemma exists_strictMono_subsubsequence_with_spanningSet_deviation_bounds
    (μ : Measure Ω) {fSeq : ℕ → Ω → E} {f : Ω → E} [SigmaFinite μ]
    {ns : ℕ → ℕ}
    (h_local : TendstoInMeasureOnFiniteMeasureSets μ (fun k ↦ fSeq (ns k)) f) :
    ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
      ∀ n,
        (μ.restrict (spanningSets μ n))
          {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (fSeq (ns (ns' n)) ω)}
          ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  have h_eventually :
      ∀ n, ∃ N, ∀ m ≥ N,
        (μ.restrict (spanningSets μ n))
          {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (fSeq (ns m) ω)}
          ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    -- On each finite exhaustion set, convergence in measure makes the deviation measures small.
    have h_restrict :=
      h_local (spanningSets μ n) (measure_spanningSets_lt_top μ n)
    rw [tendstoInMeasure_iff_dist] at h_restrict
    have h_small := h_restrict ((1 : ℝ) / (n + 1)) (by positivity)
    rw [ENNReal.tendsto_atTop_zero] at h_small
    simpa [dist_comm] using h_small ((2⁻¹ : ℝ≥0∞) ^ n) (ENNReal.pow_pos (by simp) _)
  classical
  choose N hN using h_eventually
  let ns' : ℕ → ℕ := Nat.rec (N 0) fun n m ↦ max (m + 1) (N (n + 1))
  have hns'_zero : ns' 0 = N 0 := by
    simp [ns']
  have hns'_succ_eq : ∀ n, ns' (n + 1) = max (ns' n + 1) (N (n + 1)) := by
    intro n
    simp [ns']
  have hns'_succ : ∀ n, ns' n < ns' (n + 1) := by
    intro n
    rw [hns'_succ_eq]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
  have hns' : StrictMono ns' :=
    strictMono_nat_of_lt_succ hns'_succ
  have hN_le : ∀ n, N n ≤ ns' n := by
    intro n
    cases n with
    | zero =>
        simp [hns'_zero]
    | succ n =>
        rw [hns'_succ_eq]
        exact Nat.le_max_right _ _
  refine ⟨ns', hns', ?_⟩
  intro n
  exact hN n (ns' n) (hN_le n)

/-- If on the `n`th sigma-finite spanning set the measure of deviations of size at least
`1 / (n + 1)` is at most `2⁻ⁿ`, then the sequence converges to `f` almost everywhere on each
fixed spanning set. -/
private lemma tendsto_ae_restrict_spanningSet_of_deviation_bounds
    (μ : Measure Ω) {g : ℕ → Ω → E} {f : Ω → E} [SigmaFinite μ]
    (N : ℕ)
    (h_bound : ∀ n,
      (μ.restrict (spanningSets μ n))
        {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)}
        ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    ∀ᵐ ω ∂μ.restrict (spanningSets μ N), Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω)) := by
  let ν := μ.restrict (spanningSets μ N)
  let S : ℕ → Set Ω := fun n ↦
    if n < N then univ else {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)}
  have hν_univ_lt_top : ν univ < ∞ := by
    simpa [ν, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] using
      measure_spanningSets_lt_top μ N
  have hS_le : ∀ n, ν (S n) ≤ (if n < N then ν univ else 0) + ((2⁻¹ : ℝ≥0∞) ^ n) := by
    intro n
    by_cases hn : n < N
    · simp [S, ν, hn]
    · have hmono :
          ν {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)} ≤
            (μ.restrict (spanningSets μ n))
              {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)} := by
        exact Measure.restrict_mono_set μ (monotone_spanningSets μ (le_of_not_gt hn)) _
      calc
        ν (S n)
            = ν {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)} := by simp [S, hn]
        _ ≤ (μ.restrict (spanningSets μ n))
              {ω | (1 : ℝ) / (n + 1) ≤ dist (f ω) (g n ω)} := hmono
        _ ≤ (if n < N then ν univ else 0) + ((2⁻¹ : ℝ≥0∞) ^ n) := by
              simpa [hn] using h_bound n
  have h_prefix_ne_top : ∑' n, (if n < N then ν univ else 0 : ℝ≥0∞) ≠ ∞ := by
    have h_prefix_sum :
        (∑' n, (if n < N then ν univ else 0 : ℝ≥0∞)) =
          ∑ n ∈ Finset.range N, (if n < N then ν univ else 0 : ℝ≥0∞) := by
      refine tsum_eq_sum ?_
      intro n hn
      have hn' : ¬ n < N := by
        simpa [Finset.mem_range] using hn
      simp [hn']
    rw [h_prefix_sum]
    have hsum :
        Finset.sum (Finset.range N) (fun b ↦ (if b < N then ν univ else 0 : ℝ≥0∞)) ≠ ∞ := by
      exact (ENNReal.sum_lt_top.2 fun b hb ↦ by
        simp [Finset.mem_range.mp hb, hν_univ_lt_top]).ne
    simpa using hsum
  have h_geom_ne_top : ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n) ≠ ∞ := by
    have h_geom_lt_top : ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n) < ∞ :=
      (tsum_geometric_lt_top).2 (by simp)
    exact h_geom_lt_top.ne
  have h_series_ne_top : ∑' n, ν (S n) ≠ ∞ := by
    have h_upper :
        ∑' n, ν (S n) ≤
          (∑' n, (if n < N then ν univ else 0 : ℝ≥0∞)) + ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n) := by
      calc
      ∑' n, ν (S n)
          ≤ ∑' n, ((if n < N then ν univ else 0 : ℝ≥0∞) + ((2⁻¹ : ℝ≥0∞) ^ n)) :=
            ENNReal.tsum_le_tsum hS_le
      _ = ∑' n, (if n < N then ν univ else 0 : ℝ≥0∞) + ∑' n, ((2⁻¹ : ℝ≥0∞) ^ n) := by
            rw [ENNReal.tsum_add]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h_prefix_ne_top, h_geom_ne_top⟩) h_upper
  have hμ_limsup : ν (limsup S atTop) = 0 :=
    measure_limsup_atTop_eq_zero h_series_ne_top
  have h_tendsto : ∀ ω ∈ (limsup S atTop)ᶜ, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω)) := by
    intro ω hω
    -- Outside the limsup, only finitely many deviation events occur.
    have h_eventually_not : ∀ᶠ n in atTop, ω ∉ S n := by
      rw [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at hω
      exact hω
    obtain ⟨M, hM⟩ := eventually_atTop.1 h_eventually_not
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨max (max N K) M, ?_⟩
    intro n hn
    have hNn : N ≤ n := by
      exact (le_max_left _ _).trans ((le_max_left _ _).trans hn)
    have hKn : K ≤ n := by
      exact (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    have hSn : dist (f ω) (g n ω) < (1 : ℝ) / (n + 1) := by
      have h_not_mem : ω ∉ S n := hM n ((le_max_right _ _).trans hn)
      have hnN : ¬ n < N := not_lt.mpr hNn
      simpa [S, hnN] using h_not_mem
    have hdiv_lt : (1 : ℝ) / (n + 1) < ε := by
      exact lt_of_le_of_lt (Nat.one_div_le_one_div hKn) hK
    exact lt_trans (by simpa [dist_comm] using hSn) hdiv_lt
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hμ_limsup
  rw [mem_ofPred_eq] at hω
  by_contra hlimsup
  exact hω (h_tendsto ω hlimsup)

variable [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]

/-- For a sigma-finite measure `μ` and a sequence of measurable maps into a separable metric
space with its Borel measurable structure, convergence to `f` in measure on every finite-measure
restriction is equivalent to every subsequence having a further subsequence that converges to
`f` `μ`-almost everywhere. -/
theorem tendstoInMeasureOnFiniteMeasureSets_iff_subseq_ae
    (μ : Measure Ω) {fSeq : ℕ → Ω → E} {f : Ω → E}
    [SigmaFinite μ]
    (hSeq : ∀ n, Measurable (fSeq n)) :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f ↔
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
        ∀ᵐ ω ∂μ, Tendsto (fun i ↦ fSeq (ns (ns' i)) ω) atTop (𝓝 (f ω)) := by
  refine ⟨?_, ?_⟩
  · intro h_local ns hns
    -- Extract one diagonal subsubsequence that is controlled on the whole exhaustion.
    obtain ⟨ns', hns', h_bound⟩ :=
      exists_strictMono_subsubsequence_with_spanningSet_deviation_bounds μ
        (fun A hA_fin ↦ (h_local A hA_fin).comp hns.tendsto_atTop)
    refine ⟨ns', hns', ?_⟩
    -- The restricted almost-everywhere convergence on each spanning set glues to a global one.
    refine
      (ae_tendsto_iff_forall_restrict_of_iUnion_eq_univ μ (spanningSets μ)
        (iUnion_spanningSets μ)).2 ?_
    intro N
    exact tendsto_ae_restrict_spanningSet_of_deviation_bounds μ N h_bound
  · intro h_subseq A hA_fin
    have hFinite : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hA_fin.ne
    have hSeq_restrict (n : ℕ) : AEStronglyMeasurable (fSeq n) (μ.restrict A) :=
      (hSeq n).aestronglyMeasurable
    refine (@exists_seq_tendstoInMeasure_atTop_iff Ω E _ (μ.restrict A) _
      hFinite fSeq hSeq_restrict f).2 ?_
    intro ns hns
    obtain ⟨ns', hns', h_ae⟩ := h_subseq ns hns
    exact ⟨ns', hns', ae_restrict_of_ae h_ae⟩

/-- A topology on the subtype of measurable maps `Ω → E` induces almost-everywhere convergence if
its sequential convergence is equivalent to `μ`-almost-everywhere convergence for every measurable
sequence and measurable limit. -/
def TopologyInducesAEConvergence
    (μ : Measure Ω) (τ : TopologicalSpace {g : Ω → E // Measurable g}) : Prop :=
  ∀ {fSeq : ℕ → Ω → E} {f : Ω → E}, (hf : Measurable f) →
    (hSeq : ∀ n, Measurable (fSeq n)) →
    Tendsto (fun n ↦ (⟨fSeq n, hSeq n⟩ : {g : Ω → E // Measurable g}))
      atTop (@nhds _ τ ⟨f, hf⟩) ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))

/-- On a sigma-finite measure space, suppose a sequence of measurable maps into a separable
metric space with its Borel measurable structure converges to a measurable limit in measure on
every measurable set of finite measure, but fails to converge to it almost everywhere. Then no
topology on the subtype of measurable maps induces almost-everywhere convergence. -/
theorem no_topology_inducesAEConvergence
    (μ : Measure Ω)
    [SigmaFinite μ]
    (h_not_coincide :
      ∃ fSeq : ℕ → Ω → E, ∃ f : Ω → E,
        Measurable f ∧
          (∀ n, Measurable (fSeq n)) ∧
          TendstoInMeasureOnFiniteMeasureSets μ fSeq f ∧
          ¬ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω))) :
    ¬ ∃ τ : TopologicalSpace {g : Ω → E // Measurable g},
      TopologyInducesAEConvergence μ τ := by
  rintro ⟨τ, hτ⟩
  rcases h_not_coincide with ⟨fSeq, f, hf, hSeq, h_local, h_not_ae⟩
  have h_iff :
      Tendsto (fun n ↦ (⟨fSeq n, hSeq n⟩ : {g : Ω → E // Measurable g}))
        atTop (@nhds _ τ ⟨f, hf⟩) ↔
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) :=
    hτ hf hSeq
  have h_not_tendsto :
      ¬ Tendsto (fun n ↦ (⟨fSeq n, hSeq n⟩ : {g : Ω → E // Measurable g}))
        atTop (@nhds _ τ ⟨f, hf⟩) := by
    intro h_tendsto
    exact h_not_ae (h_iff.1 h_tendsto)
  obtain ⟨s, hs, hs_frequently⟩ :=
    not_tendsto_iff_exists_frequently_notMem.1 h_not_tendsto
  obtain ⟨ns, hns, hns_not_mem⟩ := extraction_of_frequently_atTop hs_frequently
  have h_subseq :
      ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
        ∀ᵐ ω ∂μ, Tendsto (fun i ↦ fSeq (ns (ns' i)) ω) atTop (𝓝 (f ω)) :=
    (tendstoInMeasureOnFiniteMeasureSets_iff_subseq_ae μ hSeq).1
      h_local
  obtain ⟨ns', _, h_ae⟩ := h_subseq ns hns
  have h_subseq_iff :
      Tendsto
        (fun i ↦ (⟨fSeq (ns (ns' i)), hSeq (ns (ns' i))⟩ : {g : Ω → E // Measurable g}))
        atTop
        (@nhds _ τ ⟨f, hf⟩) ↔
        ∀ᵐ ω ∂μ, Tendsto (fun i ↦ fSeq (ns (ns' i)) ω) atTop (𝓝 (f ω)) :=
    hτ hf fun i ↦ hSeq _
  have h_tendsto :
      Tendsto
        (fun i ↦ (⟨fSeq (ns (ns' i)), hSeq (ns (ns' i))⟩ : {g : Ω → E // Measurable g}))
        atTop
        (@nhds _ τ ⟨f, hf⟩) :=
    h_subseq_iff.2 h_ae
  have h_mem :
      ∀ᶠ i in atTop,
        (⟨fSeq (ns (ns' i)), hSeq (ns (ns' i))⟩ : {g : Ω → E // Measurable g}) ∈ s :=
    h_tendsto.eventually hs
  have h_not_mem :
      ∀ᶠ i in atTop,
        (⟨fSeq (ns (ns' i)), hSeq (ns (ns' i))⟩ : {g : Ω → E // Measurable g}) ∉ s :=
    .of_forall fun i ↦ hns_not_mem (ns' i)
  have : ∀ᶠ i in atTop, False :=
    (h_not_mem.and h_mem).mono fun _ hi ↦ hi.1 hi.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 this
  exact (hN N le_rfl).elim

end

/-- For a finite measure, an almost-sure limit of an almost-everywhere strongly measurable
sequence agrees almost everywhere with its limit in measure. -/
theorem ae_eq_of_tendstoInMeasure_of_tendsto_ae {E : Type v} [EMetricSpace E]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : ℕ → Ω → E} {g h : Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hh : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (h ω)))
    (hg : TendstoInMeasure μ f atTop g) :
    g =ᵐ[μ] h :=
  tendstoInMeasure_ae_unique hg (tendstoInMeasure_of_tendsto_ae hf hh)

end MeasureTheory
