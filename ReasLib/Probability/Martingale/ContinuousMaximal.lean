/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.RunningSup
public import ReasLib.Probability.Process.PathRegularity
public import ReasLib.Probability.Martingale.Maximal
import ReasLib.Probability.Process.DyadicPartition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Doob inequalities in continuous time

For a martingale or nonnegative submartingale with right-continuous paths,
the terminal absolute `p`-th moment controls the tail of the running
absolute supremum for `p ≥ 1`. For `p > 1` it also bounds the
`p`-th moment of that supremum with factor `(p / (p - 1))^p`.
The argument approximates the supremum by maxima on refining dyadic grids.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u}

open TimePartition

section DoobLp

variable [mΩ : MeasurableSpace Ω]

variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration NNReal mΩ}
variable {X : NNReal → Ω → ℝ}

/-- The dyadic row `n` is sampled up to the deterministic cutoff
`⌈T⌉ 2^n`, which ensures that the terminal time `T` appears on the grid after truncation by
`min T`. -/
private def dyadicCutoff (T : NNReal) (n : ℕ) : ℕ :=
  Nat.ceil (T : ℝ) * 2 ^ n

/-- The right-dyadic approximation of `t` at mesh `2^{-n}`. -/
private def dyadicRightApprox (t : NNReal) (n : ℕ) : NNReal :=
  dyadicPartitionSequence n (dyadicCeilIndex n t)

/-- The dyadic right approximation stays to the right of the target
time. -/
private lemma le_dyadicRightApprox (t : NNReal) (n : ℕ) :
    t ≤ dyadicRightApprox t n := by
  -- Proof comment: `Nat.ceil` rounds the scaled time upward, so dividing back by `2^n` stays on
  -- or to the right of `t`.
  unfold dyadicRightApprox dyadicPartitionSequence dyadicCeilIndex
  have hpow_pos : 0 < (2 : NNReal) ^ n := by positivity
  have hceil :
      (t : ℝ) * (2 : ℝ) ^ n ≤ (Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) := by
    exact Nat.le_ceil _
  rw [le_div_iff₀ hpow_pos]
  exact_mod_cast hceil

/-- The right-dyadic approximations converge back to `t`. -/
private lemma tendsto_dyadicRightApprox (t : NNReal) :
    Tendsto (dyadicRightApprox t) atTop (𝓝 t) := by
  -- Proof comment: this is the standard `ceil (t x) / x → t` limit with `x = 2^n`.
  refine (NNReal.tendsto_coe).mp ?_
  have hlimit := (tendsto_nat_ceil_mul_div_atTop (a := (t : ℝ)) t.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 from one_lt_two))
  simpa [Function.comp_def, dyadicRightApprox, dyadicPartitionSequence, dyadicCeilIndex] using hlimit

/-- The right-dyadic approximation index is always inside the cutoff
range for the horizon `T`. -/
private lemma dyadicRightApprox_index_le_cutoff {t T : NNReal} (htT : t ≤ T) (n : ℕ) :
    dyadicCeilIndex n t ≤ dyadicCutoff T n := by
  -- Proof comment: `t ≤ T ≤ ⌈T⌉`, so after scaling by `2^n` the ceil-index for `t` is bounded by
  -- the terminal cutoff index.
  unfold dyadicCutoff dyadicCeilIndex
  refine Nat.ceil_le.mpr ?_
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := by positivity
  calc
    (t : ℝ) * (2 : ℝ) ^ n ≤ (T : ℝ) * (2 : ℝ) ^ n := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast htT) hpow_nonneg
    _ ≤ (Nat.ceil (T : ℝ) : ℝ) * (2 : ℝ) ^ n := by
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil (T : ℝ)) hpow_nonneg
    _ = ((Nat.ceil (T : ℝ) * 2 ^ n : ℕ) : ℝ) := by
      simp [Nat.cast_mul, Nat.cast_pow]

/-- The cutoff index samples the terminal time `T` exactly. -/
private lemma dyadicPointUpTo_cutoff (T : NNReal) (n : ℕ) :
    clippedDyadicPoint T n (dyadicCutoff T n) = T := by
  exact clippedDyadicPoint_eq_time_of_le_ceil T n _ (dyadicRightApprox_index_le_cutoff le_rfl n)

/-- The deterministic dyadic samples inherit a discrete filtration from
the original continuous-time filtration. -/
private def dyadicSampleFiltration (ℱ : Filtration NNReal mΩ) (T : NNReal) (n : ℕ) :
    Filtration ℕ mΩ :=
  { seq := fun k ↦ ℱ (clippedDyadicPoint T n k)
    mono' := fun _ _ hij ↦ ℱ.mono ((clippedDyadicPoint_monotone T n) hij)
    le' := fun _ ↦ ℱ.le _ }

/-- The deterministic dyadic sample of `X` along the row of mesh
`2^{-n}`. -/
private def dyadicSampleProcess (X : NNReal → Ω → ℝ) (T : NNReal) (n : ℕ) : ℕ → Ω → ℝ :=
  fun k ω ↦ X (clippedDyadicPoint T n k) ω

omit [IsFiniteMeasure μ] in
/-- Deterministic dyadic sampling preserves the martingale or
nonnegative-submartingale alternative needed for the discrete Doob inequality. -/
private lemma dyadicSample_martingaleOrSubmartingale
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    (T : NNReal) (n : ℕ) :
    Martingale (dyadicSampleProcess X T n) (dyadicSampleFiltration ℱ T n) μ ∨
      Submartingale (dyadicSampleProcess X T n) (dyadicSampleFiltration ℱ T n) μ ∧
        0 ≤ dyadicSampleProcess X T n := by
  rcases hX with hX | ⟨hX, hX_nonneg⟩
  · left
    refine ⟨?_, ?_⟩
    · -- Proof comment: each sampled time uses the same filtration slice as in the original
      -- martingale.
      intro k
      exact hX.stronglyAdapted (clippedDyadicPoint T n k)
    · -- Proof comment: the conditional expectation identity transfers along the monotone
      -- deterministic time change.
      intro i j hij
      exact hX.2 (clippedDyadicPoint T n i) (clippedDyadicPoint T n j)
        ((clippedDyadicPoint_monotone T n) hij)
  · right
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · -- Proof comment: each sampled coordinate is measurable with respect to the matching sampled
      -- filtration stage.
      intro k
      exact hX.stronglyAdapted (clippedDyadicPoint T n k)
    · -- Proof comment: the submartingale conditional-expectation inequality is stable under the
      -- deterministic monotone reindexing.
      intro i j hij
      exact hX.ae_le_condExp ((clippedDyadicPoint_monotone T n) hij)
    · -- Proof comment: integrability is inherited termwise from the original submartingale.
      intro k
      exact hX.integrable (clippedDyadicPoint T n k)
    · -- Proof comment: nonnegativity is preserved pointwise under sampling.
      intro k ω
      simpa [dyadicSampleProcess] using hX_nonneg (clippedDyadicPoint T n k) ω

omit mΩ in
/-- Every dyadic sampled value contributing to the rowwise maximum is
already one of the values entering the continuous running supremum on `[0, T]`. -/
private lemma dyadicGridAbsMax_le_continuousRunningAbsSup
    (X : NNReal → Ω → ℝ) (T : NNReal) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) ≤ runningAbsSup X T ω := by
  rw [absRunningMax_apply]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.range (dyadicCutoff T n + 1)) Finset.nonempty_range_add_one
    (fun k ↦ |dyadicSampleProcess X T n k ω|)
  rw [hk]
  exact abs_le_runningAbsSup X T ω (clippedDyadicPoint_mem_Icc T n k)

omit [IsFiniteMeasure μ] in
/-- Every dyadic row maximum is measurable. -/
private lemma dyadicGridAbsMax_measurable
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    (T : NNReal) (n : ℕ) :
    Measurable (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n)) := by
  -- Proof comment: each sampled coordinate is strongly measurable by the sampled
  -- martingale/submartingale package, and finite suprema preserve measurability.
  have hsample_sm : ∀ k, StronglyMeasurable (dyadicSampleProcess X T n k) := by
    intro k
    rcases dyadicSample_martingaleOrSubmartingale (X := X) (ℱ := ℱ) (μ := μ) hX T n with
      hXn | ⟨hXn, _⟩
    · exact (hXn.stronglyMeasurable k).mono ((dyadicSampleFiltration ℱ T n).le k)
    · exact (hXn.stronglyMeasurable k).mono ((dyadicSampleFiltration ℱ T n).le k)
  exact measurable_absRunningMax fun k _ ↦ (hsample_sm k).measurable

omit mΩ in
/-- The dyadic running maxima increase under refinement of the dyadic
grid. -/
private lemma dyadicGridAbsMax_mono (X : NNReal → Ω → ℝ) (T : NNReal) (n : ℕ) (ω : Ω) :
    absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω ≤
      absRunningMax (dyadicSampleProcess X T (n + 1)) (dyadicCutoff T (n + 1)) ω := by
  -- Each coarse sample reappears at the even index in the next row.
  have hcutoff_succ : dyadicCutoff T (n + 1) = 2 * dyadicCutoff T n := by
    simp [dyadicCutoff, pow_succ, Nat.mul_left_comm, Nat.mul_comm]
  rw [absRunningMax_apply (dyadicSampleProcess X T n)]
  refine Finset.sup'_le (H := Finset.nonempty_range_add_one) (f := fun k ↦
    |dyadicSampleProcess X T n k ω|) ?_
  intro k hk
  have hk_le : k ≤ dyadicCutoff T n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk' : 2 * k ≤ dyadicCutoff T (n + 1) := by
    rw [hcutoff_succ]
    exact Nat.mul_le_mul_left 2 hk_le
  calc
    |dyadicSampleProcess X T n k ω| = |dyadicSampleProcess X T (n + 1) (2 * k) ω| := by
      simp only [dyadicSampleProcess]
      rw [clippedDyadicPoint_refine_even]
    _ ≤ _ := abs_le_absRunningMax (dyadicSampleProcess X T (n + 1)) ω hk'

omit mΩ in
/-- Right continuity at an interior witness time produces a dyadic row
whose sampled maximum still crosses the same strict threshold. -/
private lemma rightContinuousStrictThreshold_dyadicWitness
    (hX_rc : HasRightContinuousPaths X) {a : ℝ} {t T : NNReal} {ω : Ω}
    (ht_mem : t ∈ Set.Icc (0 : NNReal) T) (ht_ltT : t < T) (ha : a < |X t ω|) :
    ∃ n : ℕ, a < absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω := by
  -- Move the strict witness along the right-dyadic approximants before taking the row maximum.
  have habs_cont :
      ContinuousWithinAt (fun s : NNReal ↦ |X s ω|) (Set.Ici t) t := by
    -- Proof comment: the sample path is right continuous, and absolute value preserves
    -- continuity.
    exact continuous_abs.continuousAt.comp_continuousWithinAt (hX_rc ω t)
  have hstrict_eventually : ∀ᶠ s in 𝓝[Set.Ici t] t, a < |X s ω| := by
    -- Proof comment: strict positivity over the threshold is open in the target variable.
    change (fun s : NNReal ↦ |X s ω|) ⁻¹' Set.Ioi a ∈ 𝓝[Set.Ici t] t
    exact habs_cont (Ioi_mem_nhds ha)
  have happrox_mem : ∀ᶠ n in atTop, dyadicRightApprox t n ∈ Set.Ici t := by
    -- Proof comment: every right-dyadic approximant stays to the right of `t`.
    exact Eventually.of_forall (fun n ↦ le_dyadicRightApprox t n)
  have happroxWithin :
      Tendsto (dyadicRightApprox t) atTop (𝓝[Set.Ici t] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicRightApprox t)
      happrox_mem
  have hstrict_approx : ∀ᶠ n in atTop, a < |X (dyadicRightApprox t n) ω| := by
    -- Proof comment: the approximating dyadic times eventually stay inside the right-continuity
    -- neighborhood on which the strict inequality is preserved.
    exact happroxWithin hstrict_eventually
  have hltT_approx : ∀ᶠ n in atTop, dyadicRightApprox t n < T := by
    -- Proof comment: because `t < T` and the approximants converge to `t`, they are eventually
    -- still strictly below the terminal time.
    exact (tendsto_dyadicRightApprox t) (Iio_mem_nhds ht_ltT)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hstrict_approx.and hltT_approx)
  let n : ℕ := n₀
  have hstrict_n : a < |X (dyadicRightApprox t n) ω| := (hn₀ n le_rfl).1
  have hltT_n : dyadicRightApprox t n < T := (hn₀ n le_rfl).2
  let k : ℕ := dyadicCeilIndex n t
  have hk : k ≤ dyadicCutoff T n :=
    dyadicRightApprox_index_le_cutoff ht_mem.2 n
  have hpoint :
      clippedDyadicPoint T n k = dyadicRightApprox t n := by
    -- Proof comment: once the approximant is strictly below `T`, truncation by `min T` disappears.
    exact min_eq_right hltT_n.le
  refine ⟨n, ?_⟩
  -- Proof comment: the chosen dyadic sample is one of the values entering the rowwise maximum.
  have hsample_le :
      |dyadicSampleProcess X T n k ω| ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω := by
    exact abs_le_absRunningMax (dyadicSampleProcess X T n) ω hk
  calc
    a < |X (dyadicRightApprox t n) ω| := hstrict_n
    _ = |dyadicSampleProcess X T n k ω| := by
      simp [dyadicSampleProcess, hpoint]
    _ ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω := hsample_le

omit mΩ in
/-- Every strict-threshold event for the continuous running supremum
is the increasing union of the dyadic strict-threshold events. -/
private lemma strictThreshold_event_iUnion_dyadic
    (hX_rc : HasRightContinuousPaths X) {a : ℝ} (ha : 0 < a) (T : NNReal) :
    {ω | ENNReal.ofReal a < runningAbsSup X T ω} =
      ⋃ n : ℕ, {ω | a < absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω} := by
  -- Split the witness time into the endpoint case `t = T` and the interior case
  -- `t < T`; only the interior branch uses right continuity.
  ext ω
  constructor
  · intro hω
    change ENNReal.ofReal a < runningAbsSup X T ω at hω
    rw [runningAbsSup_apply] at hω
    rcases lt_iSup_iff.mp hω with ⟨t, ht⟩
    have hstrict_t : a < |X t ω| := by
      exact (ENNReal.ofReal_lt_ofReal_iff').mp ht |>.1
    by_cases htT : (t : NNReal) = T
    · rw [Set.mem_iUnion]
      refine ⟨0, ?_⟩
      have hsample_le :
          |dyadicSampleProcess X T 0 (dyadicCutoff T 0) ω| ≤
            absRunningMax (dyadicSampleProcess X T 0) (dyadicCutoff T 0) ω := by
        exact abs_le_absRunningMax (dyadicSampleProcess X T 0) ω le_rfl
      have hstrict_T : a < |X T ω| := by
        simpa [htT] using hstrict_t
      calc
        a < |X T ω| := hstrict_T
        _ = |dyadicSampleProcess X T 0 (dyadicCutoff T 0) ω| := by
          simp [dyadicSampleProcess, dyadicPointUpTo_cutoff]
        _ ≤ absRunningMax (dyadicSampleProcess X T 0) (dyadicCutoff T 0) ω := hsample_le
    · have ht_ltT : (t : NNReal) < T := by
        exact lt_of_le_of_ne t.2.2 htT
      rw [Set.mem_iUnion]
      exact rightContinuousStrictThreshold_dyadicWitness (X := X) hX_rc t.2 ht_ltT hstrict_t
  · intro hω
    rw [Set.mem_iUnion] at hω
    rcases hω with ⟨n, hn⟩
    have hstrict_n :
        ENNReal.ofReal a < ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) := by
      exact (ENNReal.ofReal_lt_ofReal_iff').2 ⟨hn, lt_trans ha hn⟩
    exact lt_of_lt_of_le hstrict_n (dyadicGridAbsMax_le_continuousRunningAbsSup X T n ω)

/-- The continuous running supremum is the monotone supremum of the
dyadic running maxima. -/
private lemma continuousRunningAbsSup_eq_iSup_dyadicGrid
    (hX_rc : HasRightContinuousPaths X) (T : NNReal) (ω : Ω) :
    runningAbsSup X T ω =
      ⨆ n : ℕ, ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) := by
  -- Proof comment: the dyadic maxima are always bounded by the continuous running supremum, and
  -- the strict-threshold union shows that every positive level below the latter is attained by
  -- some dyadic row.
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_nnreal_lt ?_
    intro r hrpos hrlt
    have hω :
        ω ∈ {ω | ENNReal.ofReal (r : ℝ) < runningAbsSup X T ω} := by
      simpa using hrlt
    rw [strictThreshold_event_iUnion_dyadic (X := X) hX_rc (a := (r : ℝ))
      (show 0 < (r : ℝ) by exact_mod_cast hrpos) T] at hω
    rw [Set.mem_iUnion] at hω
    rcases hω with ⟨n, hn⟩
    have hr_le :
        (r : ℝ≥0∞) ≤ ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) := by
      exact le_of_lt (by simpa using hn)
    exact hr_le.trans (le_iSup (fun n : ℕ ↦
      ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω)) n)
  · refine iSup_le fun n ↦ ?_
    exact dyadicGridAbsMax_le_continuousRunningAbsSup X T n ω

/-- The discrete Doob tail bound on a dyadic row uses the terminal value at time `T`. -/
private lemma dyadicRow_doobLp_tail_bound
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    {p threshold : ℝ} (hp : 1 ≤ p) (hthreshold : 0 < threshold)
    (T : NNReal) (n : ℕ) :
    ENNReal.ofReal (Real.rpow threshold p) *
        μ {ω | threshold ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ := by
  simpa only [Real.rpow_eq_pow, show dyadicSampleProcess X T n (dyadicCutoff T n) = X T by
    unfold dyadicSampleProcess
    rw [dyadicPointUpTo_cutoff]] using
      MeasureTheory.doob_tail_bound (dyadicSample_martingaleOrSubmartingale hX T n)
        hp hthreshold (dyadicCutoff T n)

omit mΩ in
/-- Along each sample point, the dyadic row maxima form a monotone
sequence. -/
private lemma dyadicGridAbsMax_monotone
    (X : NNReal → Ω → ℝ) (T : NNReal) (ω : Ω) :
    Monotone fun n ↦ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω := by
  intro n m hnm
  induction hnm with
  | refl =>
      exact le_rfl
  | @step m hnm ih =>
      exact ih.trans (dyadicGridAbsMax_mono X T m ω)

omit mΩ in
/-- Every dyadic row maximum is nonnegative because it is a finite
supremum of absolute values. -/
private lemma dyadicGridAbsMax_nonneg
    (X : NNReal → Ω → ℝ) (T : NNReal) (n : ℕ) (ω : Ω) :
    0 ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω := by
  exact (abs_nonneg (dyadicSampleProcess X T n 0 ω)).trans
    (abs_le_absRunningMax (dyadicSampleProcess X T n) ω (Nat.zero_le _))

/-- The discrete Doob moment bound on a dyadic row uses the terminal value at time `T`. -/
private lemma dyadicRow_doobLp_runningMaxMoment_le
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    {p : ℝ} (hp : 1 < p) (T : NNReal) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p) ∂μ ≤
      ENNReal.ofReal (Real.rpow (p / (p - 1)) p) *
        ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ := by
  simpa only [Real.rpow_eq_pow, show dyadicSampleProcess X T n (dyadicCutoff T n) = X T by
    unfold dyadicSampleProcess
    rw [dyadicPointUpTo_cutoff]]
    using
      (MeasureTheory.lintegral_absRunningMax_rpow_le_doob
        (X := dyadicSampleProcess X T n)
        (ℱ := dyadicSampleFiltration ℱ T n)
        (μ := μ)
        (dyadicSample_martingaleOrSubmartingale
          (X := X) (ℱ := ℱ) (μ := μ) hX T n)
        hp (dyadicCutoff T n))

/-- On a finite measure space, Doob's `L^p` tail estimate for a martingale or a nonnegative
submartingale with right-continuous paths bounds the closed running-supremum tail by the
terminal absolute `p`-th moment for `p ≥ 1`. -/
public theorem doob_tail_bound_rightContinuous
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    (hX_rc : HasRightContinuousPaths X)
    {p threshold : ℝ} (hp : 1 ≤ p) (hthreshold : 0 < threshold) (T : NNReal) :
    ENNReal.ofReal (Real.rpow threshold p) *
        μ {ω | ENNReal.ofReal threshold ≤ runningAbsSup X T ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ := by
  let A : Set Ω := {ω | ENNReal.ofReal threshold ≤ runningAbsSup X T ω}
  let I : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  -- Approximate the two factors strictly and choose a dyadic row carrying enough mass.
  suffices ENNReal.ofReal (Real.rpow threshold p) * μ A ≤ I by
    simpa [A, I] using this
  refine ENNReal.mul_le_of_forall_lt ?_
  intro a' ha' b' hb'
  have ha'_ne_top : a' ≠ ∞ := ne_of_lt (lt_of_lt_of_le ha' le_top)
  have ha'_real : a'.toReal < Real.rpow threshold p := by
    simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg hthreshold.le p)] using
      (ENNReal.toReal_lt_toReal ha'_ne_top (by simp)).2 ha'
  let s : ℝ := a'.toReal ^ (1 / p)
  have hs_lt_threshold : s < threshold := by
    simpa [s, one_div] using
      (Real.rpow_inv_lt_iff_of_pos ENNReal.toReal_nonneg hthreshold.le hp_pos).2 ha'_real
  let r : ℝ := (s + threshold) / 2
  have hs_nonneg : 0 ≤ s := by
    positivity
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_lt_threshold : r < threshold := by
    dsimp [r]
    linarith
  have ha'_lt_rpow_real : a'.toReal < Real.rpow r p := by
    have hs_lt_r : s < r := by
      dsimp [r]
      linarith
    calc
      a'.toReal = Real.rpow s p := by
        symm
        simpa [s, one_div] using
          (Real.rpow_inv_rpow ENNReal.toReal_nonneg hp_pos.ne')
      _ < Real.rpow r p := Real.rpow_lt_rpow hs_nonneg hs_lt_r hp_pos
  have ha'_lt_rpow : a' < ENNReal.ofReal (Real.rpow r p) := by
    have ha'_lt_rpow_toReal :
        a'.toReal < (ENNReal.ofReal (Real.rpow r p)).toReal := by
      simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg hr_pos.le p)] using ha'_lt_rpow_real
    exact (ENNReal.toReal_lt_toReal ha'_ne_top (by simp)).1 ha'_lt_rpow_toReal
  let Er : ℕ → Set Ω := fun n ↦ {ω | r < absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω}
  have hEr_mono : Monotone Er := by
    intro n m hnm ω hω
    exact lt_of_lt_of_le hω (dyadicGridAbsMax_monotone X T ω hnm)
  have hmeasure_iUnion : μ (⋃ n : ℕ, Er n) = ⨆ n : ℕ, μ (Er n) := by
    rw [hEr_mono.measure_iUnion]
  have hA_subset_strict : A ⊆ {ω | ENNReal.ofReal r < runningAbsSup X T ω} := by
    intro ω hω
    have hr_lt :
        ENNReal.ofReal r < ENNReal.ofReal threshold := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff hthreshold).2 hr_lt_threshold
    exact lt_of_lt_of_le hr_lt hω
  have hb'_lt_iSup : b' < ⨆ n : ℕ, μ (Er n) := by
    have hstrict_union : b' < μ (⋃ n : ℕ, Er n) := by
      have hstrict :
          b' < μ {ω | ENNReal.ofReal r < runningAbsSup X T ω} := by
        exact lt_of_lt_of_le hb' (measure_mono hA_subset_strict)
      rw [strictThreshold_event_iUnion_dyadic (X := X) hX_rc hr_pos T] at hstrict
      simpa [Er] using hstrict
    rw [hmeasure_iUnion] at hstrict_union
    exact hstrict_union
  rcases lt_iSup_iff.mp hb'_lt_iSup with ⟨n, hb'_n⟩
  have hb'_le_closed :
      b' ≤ μ {ω | r ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω} := by
    have hsubset : Er n ⊆ {ω | r ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω} := by
      intro ω hω
      simpa [Er] using (le_of_lt hω : r ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω)
    exact le_of_lt (lt_of_lt_of_le hb'_n (measure_mono hsubset))
  calc
    a' * b' ≤ ENNReal.ofReal (Real.rpow r p) *
        μ {ω | r ≤ absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω} := by
          exact mul_le_mul' ha'_lt_rpow.le hb'_le_closed
    _ ≤ I := by
          simpa [I] using
            (dyadicRow_doobLp_tail_bound
              (X := X) (ℱ := ℱ) (μ := μ) hX (p := p) (threshold := r) hp hr_pos T n)

/-- For `p > 1`, the `p`-th moment of the running absolute supremum of a martingale or
nonnegative submartingale with right-continuous paths on a finite measure space is bounded
by the terminal absolute `p`-th moment times the Doob constant `(p / (p - 1))^p`. -/
public theorem lintegral_runningAbsSup_rpow_le_doob
    (hX : Martingale X ℱ μ ∨ Submartingale X ℱ μ ∧ 0 ≤ X)
    (hX_rc : HasRightContinuousPaths X)
    {p : ℝ} (hp : 1 < p) (T : NNReal) :
    ∫⁻ ω, runningAbsSup X T ω ^ p ∂μ ≤
      ENNReal.ofReal (Real.rpow (p / (p - 1)) p) *
        ∫⁻ ω, ENNReal.ofReal (Real.rpow |X T ω| p) ∂μ := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp0_le : 0 ≤ p := le_of_lt hp0
  have hpointwise :
      (fun ω ↦ runningAbsSup X T ω ^ p) =
        fun ω ↦ ⨆ n : ℕ,
          ENNReal.ofReal (Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p) := by
    funext ω
    rw [continuousRunningAbsSup_eq_iSup_dyadicGrid (X := X) hX_rc T ω]
    calc
      (⨆ n : ℕ, ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω)) ^ p =
          ⨆ n : ℕ, (ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω)) ^ p := by
            exact
              (ENNReal.orderIsoRpow p (lt_trans zero_lt_one hp)).map_iSup
                (fun n : ℕ ↦ ENNReal.ofReal (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω))
      _ = ⨆ n : ℕ, ENNReal.ofReal (Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p) := by
            congr with n
            exact ENNReal.ofReal_rpow_of_nonneg
              (dyadicGridAbsMax_nonneg X T n ω) hp0_le
  have hf_meas :
      ∀ n, AEMeasurable (fun ω ↦
        ENNReal.ofReal (Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p)) μ := by
    intro n
    have hmeas :
        Measurable (fun ω ↦ Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p) :=
      (Real.continuous_rpow_const hp0_le).measurable.comp
        (dyadicGridAbsMax_measurable (X := X) (ℱ := ℱ) (μ := μ) hX T n)
    exact hmeas.ennreal_ofReal.aemeasurable
  have hf_mono :
      ∀ᵐ ω ∂μ, Monotone fun n ↦
        ENNReal.ofReal (Real.rpow (absRunningMax (dyadicSampleProcess X T n) (dyadicCutoff T n) ω) p) := by
    refine Filter.Eventually.of_forall fun ω n m hnm ↦ ?_
    exact ENNReal.ofReal_le_ofReal <|
      Real.rpow_le_rpow
        (dyadicGridAbsMax_nonneg X T n ω)
        (dyadicGridAbsMax_monotone X T ω hnm) hp0_le
  rw [hpointwise, MeasureTheory.lintegral_iSup' hf_meas hf_mono]
  refine iSup_le fun n ↦ ?_
  exact dyadicRow_doobLp_runningMaxMoment_le
    (X := X) (ℱ := ℱ) (μ := μ) hX hp T n

end DoobLp

end ProbabilityTheory
