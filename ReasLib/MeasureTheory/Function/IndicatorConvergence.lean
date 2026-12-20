/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Function.LpConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.IndicatorConstPointwise

/-!
# Convergence of indicator sequences

Indicators of measurable sets converge in mean to zero exactly when each set
has finite measure and their measures tend to zero. The typewriter sequence
sweeps through the dyadic subintervals of the unit interval and converges to
zero in mean and in local measure, while pointwise convergence fails there.
Indicators of intervals escaping to infinity converge pointwise and in local
measure but retain unit `L¹` norm.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

noncomputable section

/-- The real-valued unit indicators of a sequence of measurable sets converge in mean to zero
with respect to `μ` if and only if every set has finite `μ`-measure and their measures tend
to zero. -/
public theorem tendstoInMean_indicator_one_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n)) :
    TendstoInMean μ (fun n ↦ (s n).indicator (fun _ ↦ (1 : ℝ))) 0 ↔
      (∀ n, μ (s n) ≠ ∞) ∧ Tendsto (fun n ↦ μ (s n)) atTop (𝓝 0) := by
  have h_integrable (n : ℕ) :
      Integrable ((s n).indicator (fun _ ↦ (1 : ℝ))) μ ↔ μ (s n) ≠ ∞ := by
    rw [integrable_indicator_iff (hs n)]
    simp [lt_top_iff_ne_top]
  have h_norm (n : ℕ) : eLpNorm ((s n).indicator (fun _ ↦ (1 : ℝ))) 1 μ = μ (s n) := by
    rw [eLpNorm_indicator_const (hs n).nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
    simp
  rw [tendstoInMean_iff]
  simp only [sub_zero, h_norm, h_integrable, integrable_zero, true_and]

/-- Lebesgue measure restricted to the half-open unit interval `(0, 1]`. -/
@[expose] public def typewriterMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- The half-open dyadic interval supporting the `n`-th term of the typewriter sequence. -/
private def typewriterSupport (n : ℕ) : Set ℝ :=
  let m := Nat.log2 (n + 1)
  let k := n + 1 - 2 ^ m
  Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

/-- The typewriter sequence on `(0, 1]`, consisting of indicators of half-open dyadic intervals. -/
public def typewriterSequence (n : ℕ) : ℝ → ℝ :=
  (typewriterSupport n).indicator (fun _ ↦ (1 : ℝ))

/-- The `n`-th typewriter term is the real unit indicator of the half-open dyadic interval
on level `m = Nat.log2 (n + 1)` at offset `k = n + 1 - 2 ^ m`. -/
public theorem typewriterSequence_eq_indicator (n : ℕ) :
    typewriterSequence n =
      (let m := Nat.log2 (n + 1)
       let k := n + 1 - 2 ^ m
       (Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)).indicator
         (fun _ ↦ (1 : ℝ))) := by
  rw [typewriterSequence, typewriterSupport]

/-- Every typewriter support is a measurable half-open interval. -/
private theorem typewriterSupport_measurable (n : ℕ) :
    MeasurableSet (typewriterSupport n) := by
  -- Unfold once: the support is literally a real `Ioc` interval.
  unfold typewriterSupport
  exact measurableSet_Ioc

/-- Each dyadic support interval stays inside `(0, 1]`. -/
private theorem typewriterSupport_subset_unitInterval (n : ℕ) :
    typewriterSupport n ⊆ Set.Ioc (0 : ℝ) 1 := by
  let m := Nat.log2 (n + 1)
  let k := n + 1 - 2 ^ m
  have hpow_le : 2 ^ m ≤ n + 1 := by
    dsimp [m]
    simpa [Nat.log2_eq_log_two] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hk_lt : k < 2 ^ m := by
    dsimp [k]
    have hlt : n + 1 < 2 ^ (m + 1) := by
      dsimp [m]
      simpa [Nat.log2_eq_log_two] using
        Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (n + 1)
    rw [pow_succ', two_mul] at hlt
    omega
  intro x hx
  have hx' :
      x ∈ Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
    simpa [typewriterSupport, m, k] using hx
  rcases hx' with ⟨hx_left, hx_right⟩
  refine ⟨?_, ?_⟩
  · -- The left endpoint is nonnegative, so membership forces `x > 0`.
    have hleft_nonneg : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ m := by positivity
    exact lt_of_le_of_lt hleft_nonneg hx_left
  · -- The right endpoint is at most `1`, so membership forces `x ≤ 1`.
    have hk_succ_le : k + 1 ≤ 2 ^ m := Nat.succ_le_of_lt hk_lt
    have hright_le_one : (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤ 1 := by
      have hk_real : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast hk_succ_le
      have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
      exact (div_le_iff₀ hpow_pos).2 (by simpa using hk_real)
    exact hx_right.trans hright_le_one

/-- The restricted measure of a typewriter support is its dyadic
length. -/
private theorem typewriterSupport_measure (n : ℕ) :
    typewriterMeasure (typewriterSupport n) =
      ENNReal.ofReal (1 / (2 : ℝ) ^ Nat.log2 (n + 1)) := by
  let m := Nat.log2 (n + 1)
  let k := n + 1 - 2 ^ m
  have hsupport :
      typewriterSupport n =
        Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
    simp [typewriterSupport, m, k]
  have hsubset :
      Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) ⊆
        Set.Ioc (0 : ℝ) 1 := by
    simpa [hsupport] using typewriterSupport_subset_unitInterval n
  have hlength :
      ((((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - ((k : ℝ) / (2 : ℝ) ^ m))
        = 1 / (2 : ℝ) ^ m := by
    rw [Nat.cast_add, Nat.cast_one, ← sub_div]
    ring
  -- Reduce the restricted measure to the plain interval length.
  rw [hsupport, typewriterMeasure, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.mpr hsubset, Real.volume_Ioc]
  exact congrArg ENNReal.ofReal hlength

/-- The `L¹` norm of a typewriter term is exactly the length of its
support interval. -/
public theorem typewriterSequence_eLpNorm (n : ℕ) :
    eLpNorm (typewriterSequence n) 1 typewriterMeasure =
      ENNReal.ofReal (1 / (2 : ℝ) ^ Nat.log2 (n + 1)) := by
  have hs : MeasurableSet (typewriterSupport n) := typewriterSupport_measurable n
  -- The indicator takes only the value `1`, so the seminorm is the support measure.
  rw [typewriterSequence,
    eLpNorm_indicator_const hs.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
    typewriterSupport_measure]
  simp

/-- The `k`-th interval on level `m` occurs at index `2^m - 1 + k`. -/
private theorem typewriterSupport_eq_levelInterval {m k : ℕ} (hk : k < 2 ^ m) :
    typewriterSupport ((2 ^ m - 1) + k) =
      Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
  have hpow_pos : 0 < 2 ^ m := by positivity
  have hlog : Nat.log2 (((2 ^ m - 1) + k) + 1) = m := by
    rw [Nat.log2_eq_log_two]
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · omega
    · have hlt : ((2 ^ m - 1) + k) + 1 < 2 ^ m + 2 ^ m := by
        omega
      simpa [pow_succ', two_mul, add_comm, add_left_comm, add_assoc] using hlt
  have hsub : (((2 ^ m - 1) + k) + 1) - 2 ^ m = k := by
    omega
  -- Route correction: normalize the index so `log2` reads off the chosen dyadic level.
  simp [typewriterSupport, hlog, hsub]

/-- Every `x ∈ (0, 1]` lies in a dyadic interval on each level. -/
private theorem exists_typewriterIntervalAtLevel {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ) :
    ∃ k : ℕ,
      k < 2 ^ m ∧
        x ∈ Set.Ioc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
  let c : ℕ := Nat.ceil (x * (2 : ℝ) ^ m)
  let k : ℕ := c - 1
  have hx_pos : 0 < x := hx.1
  have hx_le_one : x ≤ 1 := hx.2
  have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
  have hc_pos : 0 < c := by
    dsimp [c]
    apply Nat.ceil_pos.mpr
    positivity
  have hc_le : c ≤ 2 ^ m := by
    dsimp [c]
    refine Nat.ceil_le.2 ?_
    calc
      x * (2 : ℝ) ^ m ≤ 1 * (2 : ℝ) ^ m := by gcongr
      _ = ((2 ^ m : ℕ) : ℝ) := by simp
  have hk_lt : k < 2 ^ m := by
    dsimp [k]
    omega
  have hk_lt_ceil_nat : k < c := by
    dsimp [k]
    omega
  have hleft_num : (k : ℝ) < x * (2 : ℝ) ^ m := by
    exact Nat.lt_ceil.1 hk_lt_ceil_nat
  have hright_num : x * (2 : ℝ) ^ m ≤ c := by
    dsimp [c]
    simpa using (Nat.le_ceil (x * (2 : ℝ) ^ m))
  have hk_succ : k + 1 = c := by
    dsimp [k]
    omega
  refine ⟨k, hk_lt, ?_⟩
  constructor
  · -- Dividing the lower estimate by a positive power of `2` places `x` above the left endpoint.
    exact (div_lt_iff₀ hpow_pos).2 (by simpa [mul_comm] using hleft_num)
  · -- Dividing the upper estimate by the same positive factor places `x` below the right endpoint.
    have hright : x ≤ (c : ℝ) / (2 : ℝ) ^ m := by
      exact (le_div_iff₀ hpow_pos).2 (by simpa [mul_comm] using hright_num)
    simpa [hk_succ] using hright

/-- Every point of `(0,1]` belongs to infinitely many typewriter
supports. -/
private theorem typewriterSupport_frequentlyMem {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ᶠ n in atTop, x ∈ typewriterSupport n := by
  rw [Nat.frequently_atTop_iff_infinite]
  rw [Set.infinite_iff_exists_gt]
  intro N
  let m := Nat.log2 (N + 1) + 1
  obtain ⟨k, hk_lt, hk_mem⟩ := exists_typewriterIntervalAtLevel hx m
  refine ⟨((2 ^ m - 1) + k : ℕ), ?_, ?_⟩
  · simpa [typewriterSupport_eq_levelInterval hk_lt] using hk_mem
  · have hpow_pos : 0 < 2 ^ m := by positivity
    have hlt : N + 1 < 2 ^ m := by
      dsimp [m]
      simpa [Nat.log2_eq_log_two] using
        Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (N + 1)
    omega

/-- At every point of `(0, 1]`, the typewriter sequence fails to converge to `0`. -/
public theorem typewriterSequence_not_tendsto_zero_at {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ Tendsto (fun n ↦ typewriterSequence n x) atTop (𝓝 (0 : ℝ)) := by
  intro h
  have h' :
      Tendsto
        (fun n ↦ (typewriterSupport n).indicator (fun _ ↦ (1 : ℝ)) x)
        atTop
        (𝓝 ((∅ : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x)) := by
    simpa only [typewriterSequence, Set.indicator_empty, Pi.zero_apply] using h
  have h_eventually :
      ∀ᶠ n in atTop, x ∈ typewriterSupport n ↔ x ∈ (∅ : Set ℝ) := by
    exact
      (tendsto_indicator_const_apply_iff_eventually (L := atTop)
        (A := (∅ : Set ℝ)) (As := typewriterSupport) (1 : ℝ) x).1 h'
  have h_not_mem : ∀ᶠ n in atTop, x ∉ typewriterSupport n := by
    simpa only [Set.mem_empty_iff_false, iff_false] using h_eventually
  exact typewriterSupport_frequentlyMem hx h_not_mem

-- Proof sketch: the support of `typewriterSequence n` is a bounded measurable interval inside
-- `(0, 1]`, so its indicator is measurable and has finite integral against `typewriterMeasure`.
/-- Each term of the typewriter sequence is integrable on `(0, 1]`. -/
private theorem typewriterSequence_integrable (n : ℕ) :
    Integrable (typewriterSequence n) typewriterMeasure := by
  have hs : MeasurableSet (typewriterSupport n) := typewriterSupport_measurable n
  -- Integrability reduces to finite measure of the support interval.
  rw [typewriterSequence, integrable_indicator_iff hs]
  refine integrableOn_const ?_
  rw [typewriterSupport_measure]
  simp

-- Proof sketch: compute the `L¹` norm of `typewriterSequence n` as the length of its dyadic
-- support, which tends to `0`, while every point of `(0, 1]` lies in a dyadic interval
-- at each generation, so the pointwise values are repeatedly `1` and cannot converge to `0`.
/-- The typewriter sequence converges to `0` in mean (`L¹`) on `(0, 1]`. -/
private theorem typewriterSequence_tendstoInMean :
    TendstoInMean typewriterMeasure typewriterSequence 0 := by
  refine (tendstoInMean_iff).2 ?_
  refine ⟨typewriterSequence_integrable, ?_, ?_⟩
  · exact integrable_zero (α := ℝ) (ε' := ℝ) typewriterMeasure
  have hbound :
      ∀ n, (1 : ℝ) / (2 : ℝ) ^ Nat.log2 (n + 1) ≤ 2 / (((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hle :
        ((n + 1 : ℝ) / 2) ≤ (2 : ℝ) ^ Nat.log2 (n + 1) := by
      have hlt_nat : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := by
        simpa [Nat.log2_eq_log_two] using
          Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (n + 1)
      have hlt_real : (n + 1 : ℝ) < (2 : ℝ) ^ (Nat.log2 (n + 1) + 1) := by
        exact_mod_cast hlt_nat
      rw [pow_succ', mul_comm] at hlt_real
      have : ((n + 1 : ℝ) / 2) < (2 : ℝ) ^ Nat.log2 (n + 1) := by
        exact (div_lt_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
          (by simpa [mul_comm] using hlt_real)
      exact this.le
    calc
      1 / (2 : ℝ) ^ Nat.log2 (n + 1) ≤ 1 / ((n + 1 : ℝ) / 2) := by
        exact one_div_le_one_div_of_le (by positivity) hle
      _ = 2 / (((n + 1 : ℕ) : ℝ)) := by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hn.ne']
  have h_rhs :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) / (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).comp (tendsto_add_atTop_nat 1)
  have h_real :
      Tendsto (fun n ↦ (1 : ℝ) / (2 : ℝ) ^ Nat.log2 (n + 1)) atTop (𝓝 0) := by
    have h_nonneg : ∀ n, (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ Nat.log2 (n + 1) := by
      intro n
      positivity
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs h_nonneg ?_
    intro n
    exact hbound n
  -- Transport the real estimate through `ENNReal.ofReal`.
  simpa only [sub_zero, typewriterSequence_eLpNorm, ENNReal.ofReal_zero] using
    ENNReal.tendsto_ofReal h_real

/-- The typewriter sequence does not converge to `0` almost everywhere on `(0, 1]`. -/
private theorem typewriterSequence_not_tendstoAlmostEverywhere :
    ¬ ∀ᵐ ω ∂typewriterMeasure, Tendsto (fun n ↦ typewriterSequence n ω) atTop (𝓝 (0 : ℝ)) := by
  intro h_ae
  have h_bad_null :
      typewriterMeasure
        {ω : ℝ | ¬ Tendsto (fun n ↦ typewriterSequence n ω) atTop (𝓝 (0 : ℝ))} = 0 := by
    simpa [ae_iff] using h_ae
  have hsubset :
      Set.Ioc (0 : ℝ) 1 ⊆
        {ω : ℝ | ¬ Tendsto (fun n ↦ typewriterSequence n ω) atTop (𝓝 (0 : ℝ))} := by
    intro x hx
    exact typewriterSequence_not_tendsto_zero_at hx
  have h_unit_null : typewriterMeasure (Set.Ioc (0 : ℝ) 1) = 0 :=
    measure_mono_null hsubset h_bad_null
  have h_unit_measure : typewriterMeasure (Set.Ioc (0 : ℝ) 1) = 1 := by
    -- The restricted measure of the whole unit interval is just its Lebesgue length.
    rw [typewriterMeasure, Measure.restrict_apply measurableSet_Ioc, Set.inter_self,
      Real.volume_Ioc]
    norm_num
  rw [h_unit_measure] at h_unit_null
  exact one_ne_zero h_unit_null

/-- The typewriter sequence converges to `0` in mean (`L¹`) but does not
converge to `0` almost everywhere. -/
public theorem typewriterSequence_tendstoInMean_not_ae :
    TendstoInMean typewriterMeasure typewriterSequence 0 ∧
      ¬ ∀ᵐ ω ∂typewriterMeasure, Tendsto (fun n ↦ typewriterSequence n ω) atTop (𝓝 (0 : ℝ)) :=
  ⟨typewriterSequence_tendstoInMean, typewriterSequence_not_tendstoAlmostEverywhere⟩

/-- For Lebesgue measure restricted to `(0, 1]`, the typewriter sequence converges to zero
in mean and hence on every finite-measure restriction in measure, but fails to converge to
zero almost everywhere. -/
public theorem typewriterSequence_tendstoInLocalMeasure_not_ae :
    TendstoInMeasureOnFiniteMeasureSets typewriterMeasure typewriterSequence 0 ∧
      ¬ ∀ᵐ ω ∂typewriterMeasure, Tendsto (fun n ↦ typewriterSequence n ω) atTop (𝓝 (0 : ℝ)) :=
  ⟨tendstoInMeasureOnFiniteMeasureSets_of_mean typewriterMeasure
      typewriterSequence_tendstoInMean_not_ae.1,
    typewriterSequence_tendstoInMean_not_ae.2⟩

/-- The sequence of indicator functions of the closed unit intervals `[n, n + 1]` on the real line. -/
@[expose] public def escapingIndicatorSequence (n : ℕ) : ℝ → ℝ :=
  (Set.Icc (n : ℝ) (n + 1)).indicator (fun _ ↦ (1 : ℝ))

/-- The `L¹` norm of each translated unit-interval indicator is `1`. -/
public theorem escapingIndicatorSequence_eLpNorm (n : ℕ) :
    eLpNorm (escapingIndicatorSequence n) 1 (volume : Measure ℝ) = 1 := by
  -- The translated interval always has Lebesgue measure `1`.
  rw [escapingIndicatorSequence,
    eLpNorm_indicator_const nullMeasurableSet_Icc one_ne_zero ENNReal.one_ne_top, Real.volume_Icc]
  simp

/-- The indicators of the translated closed unit intervals converge to zero at every real point,
since each fixed point eventually lies to the left of the intervals. -/
public theorem escapingIndicatorSequence_tendsto_zero_at (x : ℝ) :
    Tendsto (fun n ↦ escapingIndicatorSequence n x) atTop (𝓝 (0 : ℝ)) := by
  have h_eventually : ∀ᶠ n : ℕ in atTop, x < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop x
  have h_zero : ∀ᶠ n in atTop, escapingIndicatorSequence n x = 0 := by
    filter_upwards [h_eventually] with n hn
    have hx_not_mem : x ∉ Set.Icc (n : ℝ) (n + 1) := by
      exact fun hx_mem ↦ (not_le_of_gt hn) hx_mem.1
    simp [escapingIndicatorSequence, hx_not_mem]
  -- Eventually the sequence is constantly zero at the chosen point.
  exact tendsto_nhds_of_eventually_eq h_zero

-- Proof sketch: each translated unit interval is measurable and has finite Lebesgue measure, so
-- its indicator function is Lebesgue integrable.
/-- Each translated interval indicator is integrable with respect to Lebesgue measure. -/
public theorem escapingIndicatorSequence_integrable (n : ℕ) :
    Integrable (escapingIndicatorSequence n) (volume : Measure ℝ) := by
  -- Integrability again reduces to finite measure of the support interval.
  rw [escapingIndicatorSequence, integrable_indicator_iff measurableSet_Icc]
  refine integrableOn_const ?_
  rw [Real.volume_Icc]
  simp

-- Proof sketch: for each fixed `x : ℝ`, the intervals `[n, n + 1]` eventually lie to the right of
-- `x`, so the sequence is eventually `0` at `x`; however every term has `L¹` norm equal to `1`,
-- so the sequence cannot converge to `0` in `L¹`.
/-- The translated unit-interval indicators converge to `0` almost everywhere. -/
private theorem escapingIndicatorSequence_tendstoAlmostEverywhere :
    ∀ᵐ ω ∂volume, Tendsto (fun n ↦ escapingIndicatorSequence n ω) atTop (𝓝 (0 : ℝ)) := by
  -- The pointwise limit is already eventually constant, so the a.e. statement is immediate.
  exact ae_of_all _ escapingIndicatorSequence_tendsto_zero_at

/-- The translated unit-interval indicators do not converge to `0` in mean (`L¹`). -/
private theorem escapingIndicatorSequence_not_tendstoInMean :
    ¬ TendstoInMean volume escapingIndicatorSequence 0 := by
  intro h_mean
  have h_zero :=
    ((tendstoInMean_indicator_one_zero_iff volume
      (fun n : ℕ ↦ Set.Icc (n : ℝ) (n + 1)) (fun _ ↦ measurableSet_Icc)).1 h_mean).2
  have h_measure (n : ℕ) : volume (Set.Icc (n : ℝ) (n + 1)) = 1 := by
    rw [Real.volume_Icc]
    simp
  have h_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop (𝓝 1) := tendsto_const_nhds
  rw [show (fun n : ℕ ↦ volume (Set.Icc (n : ℝ) (n + 1))) = fun _ ↦ 1 from
    funext h_measure] at h_zero
  exact one_ne_zero (tendsto_nhds_unique h_one h_zero)

/-- The translated unit-interval indicators converge to `0` almost
everywhere but do not converge to `0` in mean (`L¹`). -/
public theorem escapingIndicatorSequence_tendsto_ae_not_tendstoInMean :
    (∀ᵐ ω ∂volume, Tendsto (fun n ↦ escapingIndicatorSequence n ω) atTop (𝓝 (0 : ℝ))) ∧
      ¬ TendstoInMean volume escapingIndicatorSequence 0 :=
  ⟨escapingIndicatorSequence_tendstoAlmostEverywhere,
    escapingIndicatorSequence_not_tendstoInMean⟩

/-- Each translated unit-interval indicator is almost everywhere strongly measurable for
Lebesgue measure. -/
private theorem escapingIndicatorSequence_aestronglyMeasurable (n : ℕ) :
    AEStronglyMeasurable (escapingIndicatorSequence n) (volume : Measure ℝ) :=
  (escapingIndicatorSequence_integrable n).aestronglyMeasurable

/-- The translated unit-interval indicators converge to zero almost everywhere and hence in
measure on every finite-measure restriction of Lebesgue measure, but fail to converge to zero
in mean for Lebesgue measure on the whole real line. -/
public theorem escapingIndicatorSequence_tendstoInLocalMeasure_not_mean :
    TendstoInMeasureOnFiniteMeasureSets volume escapingIndicatorSequence 0 ∧
      ¬ TendstoInMean volume escapingIndicatorSequence 0 :=
  ⟨tendstoInMeasureOnFiniteMeasureSets_of_tendsto_ae volume
      escapingIndicatorSequence_aestronglyMeasurable
      escapingIndicatorSequence_tendsto_ae_not_tendstoInMean.1,
    escapingIndicatorSequence_tendsto_ae_not_tendstoInMean.2⟩

end

end MeasureTheory
