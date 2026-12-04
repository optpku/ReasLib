/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import ReasLib.Probability.Process.Basic
import Mathlib.Tactic.Linarith

/-!
# Renewal counts and arrival times

Interarrival times give arrival times by partial summation. For strictly increasing
arrival times tending to infinity, the count at time `t` is the sum of the indicators
that successive arrivals have occurred by `t`. Integrating gives a sum of arrival
probabilities.

The renewal process agrees with the infimum count on paths with positive first
arrival and divergent arrival times and is zero on the remaining paths. The module
proves coordinate measurability and expresses count and increment events on finite
time grids as inequalities involving arrival times.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- The `n`th arrival time of a `0`-indexed interarrival sequence is
the sum of its first `n` interarrivals. -/
@[expose] def arrivalTime (W : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ Finset.range n, W i ω

/-- The initial arrival time is `0`. -/
@[simp] theorem arrivalTime_zero (W : ℕ → Ω → ℝ) :
    arrivalTime W 0 = 0 := by
  -- Proof comment: the empty partial sum is zero.
  funext ω
  simp [arrivalTime]

/-- The next arrival time adds the next interarrival. -/
@[simp] theorem arrivalTime_succ (W : ℕ → Ω → ℝ) (n : ℕ) :
    arrivalTime W (n + 1) = arrivalTime W n + W n := by
  -- Proof comment: split the range sum at the final index.
  funext ω
  simp [arrivalTime, Finset.sum_range_succ]

/-- The renewal count is the smallest index whose next arrival exceeds
the observation time. -/
@[expose] noncomputable def renewalCount (W : ℕ → Ω → ℝ) : NNReal → Ω → ℕ :=
  fun t ω ↦ sInf {n : ℕ | t < arrivalTime W (n + 1) ω}

/-- On a genuine renewal path, the count inequality `n < N_t`
is equivalent to saying that the `(n + 1)`st arrival has already occurred by time `t`. -/
theorem lt_renewalCount_iff_arrivalTime_le
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω} {n : ℕ}
    (h_arrival_strict : StrictMono (fun m ↦ arrivalTime W m ω))
    (h_arrival_tendsto : Tendsto (fun m ↦ arrivalTime W m ω) atTop atTop) :
    n < renewalCount W t ω ↔ arrivalTime W (n + 1) ω ≤ t := by
  let S : Set ℕ := {m : ℕ | t < arrivalTime W (m + 1) ω}
  have h_nonempty : S.Nonempty := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 h_arrival_tendsto ((t : ℝ) + 1)).exists
    have hN_pos : 0 < N := by
      by_contra hN_zero
      have hN_eq : N = 0 := Nat.eq_zero_of_not_pos hN_zero
      have hle : (t : ℝ) + 1 ≤ arrivalTime W 0 ω := by
        simpa [hN_eq] using hN
      simp [arrivalTime_zero] at hle
      exact (not_le_of_gt (add_pos_of_nonneg_of_pos t.2 zero_lt_one)) hle
    refine ⟨N - 1, ?_⟩
    have hle : (t : ℝ) + 1 ≤ arrivalTime W N ω := hN
    have hlt : (t : ℝ) < arrivalTime W N ω := by
      linarith
    have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN_pos)
    change (t : ℝ) < arrivalTime W ((N - 1) + 1) ω
    rw [hpred]
    exact hlt
  constructor
  · intro hn
    by_contra harrival
    have hmem : n ∈ S := by
      -- Proof comment: if `T_(n+1)` already exceeds `t`, then `n` lies in the defining set.
      exact lt_of_not_ge harrival
    have hsInf_le : sInf S ≤ n := Nat.sInf_le hmem
    exact not_lt_of_ge hsInf_le (by simpa [renewalCount, S] using hn)
  · intro harrival
    have hsInf_mem : sInf S ∈ S := Nat.sInf_mem h_nonempty
    have hsInf_lt : t < arrivalTime W (sInf S + 1) ω := by
      simpa [S] using hsInf_mem
    by_contra hn
    have hsInf_le : sInf S ≤ n := Nat.not_lt.mp (by simpa [renewalCount, S] using hn)
    have hupper_le :
        arrivalTime W (sInf S + 1) ω ≤ arrivalTime W (n + 1) ω :=
      h_arrival_strict.monotone (Nat.succ_le_succ hsInf_le)
    exact not_lt_of_ge (le_trans hupper_le harrival) hsInf_lt

/-- On a genuine renewal path, the renewal count is the tail-indicator
series of the arrival-time events `T_(n+1) ≤ t`. -/
theorem renewalCount_eq_tsum_arrivalIndicators
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    (renewalCount W t ω : ℝ) =
      ∑' n : ℕ, if arrivalTime W (n + 1) ω ≤ t then (1 : ℝ) else 0 := by
  let N := renewalCount W t ω
  have htail_zero :
      ∀ n ∉ Finset.range N,
        (if arrivalTime W (n + 1) ω ≤ t then (1 : ℝ) else 0) = 0 := by
    intro n hn
    have hN_le : N ≤ n := by
      exact Nat.not_lt.mp (by simpa [N, Finset.mem_range] using hn)
    have harrival_not_le : ¬ arrivalTime W (n + 1) ω ≤ t := by
      intro hle
      have hn_lt :
          n < renewalCount W t ω :=
        (lt_renewalCount_iff_arrivalTime_le W h_arrival_strict h_arrival_tendsto).2 hle
      exact (Nat.not_lt.mpr hN_le) hn_lt
    -- Proof comment: once `n` lies beyond `N_t - 1`, the pathwise strip characterization forces
    -- the corresponding tail indicator to vanish.
    exact ite_eq_right harrival_not_le
  calc
    (renewalCount W t ω : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) := by
      -- Proof comment: the finite sum of `1`s over `range N_t` is exactly the count `N_t`.
      simp [N]
    _ = ∑ n ∈ Finset.range N, if arrivalTime W (n + 1) ω ≤ t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn_lt :
          n < renewalCount W t ω := by
        simpa [N, Finset.mem_range] using hn
      have harrival_le :
          arrivalTime W (n + 1) ω ≤ t :=
        (lt_renewalCount_iff_arrivalTime_le W h_arrival_strict h_arrival_tendsto).1 hn_lt
      -- Proof comment: inside `range N_t`, each tail indicator is equal to `1`.
      exact (ite_eq_left harrival_le).symm
    _ = ∑' n : ℕ, if arrivalTime W (n + 1) ω ≤ t then (1 : ℝ) else 0 := by
      -- Proof comment: the indicator family has finite support, so the `tsum` reduces to the
      -- corresponding finite sum.
      symm
      exact tsum_eq_sum htail_zero

/-- On a genuine renewal path, the renewal count also equals the
`ENNReal` tail-indicator series of the events `T_(n+1) ≤ t`. -/
theorem renewalCount_eq_tsum_arrivalIndicatorsENNReal
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    (renewalCount W t ω : ENNReal) =
      ∑' n : ℕ,
        Set.indicator {ω' | arrivalTime W (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω := by
  let N := renewalCount W t ω
  have htail_zero :
      ∀ n ∉ Finset.range N,
        Set.indicator {ω' | arrivalTime W (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω = 0 := by
    intro n hn
    have hN_le : N ≤ n := by
      exact Nat.not_lt.mp (by simpa [N, Finset.mem_range] using hn)
    have harrival_not_le : ¬ arrivalTime W (n + 1) ω ≤ t := by
      intro hle
      have hn_lt :
          n < renewalCount W t ω :=
        (lt_renewalCount_iff_arrivalTime_le W h_arrival_strict h_arrival_tendsto).2 hle
      exact (Nat.not_lt.mpr hN_le) hn_lt
    -- Proof comment: beyond the renewal count the corresponding `ENNReal` indicator vanishes.
    simpa [arrivalTime_succ] using harrival_not_le
  calc
    (renewalCount W t ω : ENNReal) = ∑ n ∈ Finset.range N, (1 : ENNReal) := by
      -- Proof comment: the finite sum of `1`s over `range N_t` is exactly the count `N_t`.
      simp [N]
    _ = ∑ n ∈ Finset.range N,
          Set.indicator {ω' | arrivalTime W (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      have hn_lt :
          n < renewalCount W t ω := by
        simpa [N, Finset.mem_range] using hn
      have harrival_le :
          arrivalTime W (n + 1) ω ≤ t :=
        (lt_renewalCount_iff_arrivalTime_le W h_arrival_strict h_arrival_tendsto).1 hn_lt
      -- Proof comment: inside `range N_t`, each `ENNReal` indicator is equal to `1`.
      have hmem : ω ∈ {ω' | arrivalTime W (n + 1) ω' ≤ t} := harrival_le
      rw [Set.indicator_of_mem hmem]
    _ = ∑' n : ℕ,
          Set.indicator {ω' | arrivalTime W (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω := by
      -- Proof comment: the `ENNReal` indicator family has finite support, so the `tsum` reduces
      -- to the finite prefix sum.
      symm
      exact tsum_eq_sum htail_zero

/-- If arrival times almost surely increase strictly and tend to infinity, and each
successor arrival time is a.e. measurable, the nonnegative integral of the renewal
count equals the sum of the probabilities of the successor arrivals by time `t`. -/
theorem lintegral_renewalCount_eq_tsum
    [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ) (t : NNReal)
    (hPath : ∀ᵐ ω ∂P, StrictMono (fun n ↦ arrivalTime X n ω) ∧
      Tendsto (fun n ↦ arrivalTime X n ω) atTop atTop)
    (hMeas : ∀ n : ℕ, AEMeasurable (arrivalTime X (n + 1)) P) :
    (∫⁻ ω, (renewalCount X t ω : ENNReal) ∂P) =
      ∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t} := by
  have hseries_ae :
      ∀ᵐ ω ∂P,
        (renewalCount X t ω : ENNReal) =
          ∑' n : ℕ,
            Set.indicator {ω' | arrivalTime X (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω := by
    filter_upwards [hPath] with ω hω
    exact renewalCount_eq_tsum_arrivalIndicatorsENNReal X hω.1 hω.2
  calc
    (∫⁻ ω, (renewalCount X t ω : ENNReal) ∂P) =
        ∫⁻ ω,
          ∑' n : ℕ,
            Set.indicator {ω' | arrivalTime X (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω ∂P := by
          -- Proof comment: replace the renewal count by the almost-sure indicator expansion.
          refine lintegral_congr_ae hseries_ae
    _ = ∑' n : ℕ,
          ∫⁻ ω,
            Set.indicator {ω' | arrivalTime X (n + 1) ω' ≤ t} (fun _ ↦ (1 : ENNReal)) ω ∂P := by
          -- Proof comment: each indicator is a.e. measurable, so the `lintegral` commutes with
          -- the countable sum.
          rw [lintegral_tsum]
          intro n
          refine aemeasurable_const.indicator₀ ?_
          exact nullMeasurableSet_le
            (hMeas n)
            aemeasurable_const
    _ = ∑' n : ℕ, P {ω | arrivalTime X (n + 1) ω ≤ t} := by
          -- Proof comment: the `lintegral` of an indicator of `1` is exactly the measure of the
          -- underlying event, even with only null measurability available.
          refine tsum_congr fun n ↦ ?_
          simpa only [Pi.one_def] using
            (lintegral_indicator_one₀
              (μ := P)
              (s := {ω | arrivalTime X (n + 1) ω ≤ t})
              (hs := nullMeasurableSet_le
                (hMeas n)
                aemeasurable_const))

/-- Splitting at time `m`, the later arrival time `T_(m+n)` is the
initial prefix `T_m` plus the sum over the contiguous block of interarrivals starting at `m`. -/
theorem arrivalTime_add (W : ℕ → Ω → ℝ) (m n : ℕ) (ω : Ω) :
    arrivalTime W (m + n) ω = arrivalTime W m ω + ∑ i ∈ Finset.range n, W (m + i) ω := by
  -- Proof comment: rewrite the long partial sum as the sum over the first `m` terms plus the
  -- shifted tail block of length `n`.
  simpa [arrivalTime] using (Finset.sum_range_add (fun i ↦ W i ω) m n)

/-- The raw renewal count minus its time-zero value. It starts at zero on every path
and agrees with the raw count whenever the first arrival is strictly positive. -/
@[expose] noncomputable def normalizedRenewalCount (W : ℕ → Ω → ℝ) : NNReal → Ω → ℕ :=
  fun t ω ↦ renewalCount W t ω - renewalCount W 0 ω

/-- The renewal process equals the raw infimum count on paths with strictly positive first
arrival and arrival times tending to infinity, and is the zero process on all other paths. -/
@[expose] noncomputable def renewalProcess (W : ℕ → Ω → ℝ) : NNReal → Ω → ℕ :=
  by
    classical
    exact fun t ω ↦
      if h_good :
          0 < arrivalTime W 1 ω ∧
            Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop then
        renewalCount W t ω
      else
        0

/-- On a genuine renewal path, the public renewal count agrees with the raw textbook `sInf`
count. -/
theorem renewalProcess_eq_renewalCount
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_first_arrival : 0 < arrivalTime W 1 ω)
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    renewalProcess W t ω = renewalCount W t ω := by
  -- Proof comment: on a genuine renewal path, the public process takes the raw `sInf` branch.
  rw [renewalProcess]
  split_ifs with h_good
  · rfl
  · exact (h_good ⟨h_first_arrival, h_arrival_tendsto⟩).elim

/-- On a genuine renewal path whose first arrival is strictly after `0`, the normalized
zero-started count agrees with the raw textbook renewal count. -/
theorem normalizedRenewalCount_eq_renewalCount
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_first_arrival : 0 < arrivalTime W 1 ω) :
    normalizedRenewalCount W t ω = renewalCount W t ω := by
  have hraw_zero : renewalCount W 0 ω = 0 := by
    -- Proof comment: the first arrival already occurs strictly after `0`, so `0` belongs to the
    -- defining set and forces the `Nat.sInf` to be zero.
    rw [renewalCount, Nat.sInf_eq_zero]
    exact Or.inl (by simpa using h_first_arrival)
  -- Proof comment: the normalized count subtracts the raw count at time `0`, which vanishes on
  -- genuine renewal paths.
  simp [normalizedRenewalCount, hraw_zero]

/-- On a genuine renewal path, the public renewal counting process is exactly the textbook `sInf`
count. -/
@[simp] theorem renewalProcess_eq_sInf
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_first_arrival : 0 < arrivalTime W 1 ω)
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    renewalProcess W t ω = sInf { n : ℕ | t < arrivalTime W (n + 1) ω } := by
  -- Proof comment: expand the raw renewal count after moving to the genuine-path branch.
  rw [renewalProcess_eq_renewalCount W h_first_arrival h_arrival_tendsto,
    renewalCount]

/-- If the arrival times along a sample path diverge to `∞`, then `renewalProcess W t ω`
is characterized by the usual inequalities `T_N(ω) ≤ t < T_(N+1)(ω)`. This is the public bridge
from the concrete `sInf`-definition to the textbook renewal-count inequalities. -/
theorem renewalProcess_spec
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_first_arrival : 0 < arrivalTime W 1 ω)
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    arrivalTime W (renewalProcess W t ω) ω ≤ t ∧
      t < arrivalTime W (renewalProcess W t ω + 1) ω := by
  let S : Set ℕ := {n : ℕ | t < arrivalTime W (n + 1) ω}
  have h_nonempty : S.Nonempty := by
    obtain ⟨N, hN⟩ := (tendsto_atTop.1 h_arrival_tendsto ((t : ℝ) + 1)).exists
    have hN_pos : 0 < N := by
      by_contra hN_zero
      have ht_nonneg : 0 ≤ (t : ℝ) := t.2
      have hN_eq_zero : N = 0 := Nat.eq_zero_of_not_pos hN_zero
      have hle_zero : (t : ℝ) + 1 ≤ 0 := by
        simpa [hN_eq_zero, arrivalTime] using hN
      linarith
    refine ⟨N - 1, ?_⟩
    have hlt : (t : ℝ) < arrivalTime W N ω := by
      have hle : (t : ℝ) + 1 ≤ arrivalTime W N ω := hN
      linarith
    have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN_pos)
    exact (show (t : ℝ) < arrivalTime W ((N - 1) + 1) ω by simpa [hpred] using hlt)
  have hupper :
      t < arrivalTime W (renewalProcess W t ω + 1) ω := by
    -- Proof comment: `Nat.sInf_mem` puts the renewal count itself in the defining strict-inequality
    -- set.
    have hmem : sInf S ∈ S := Nat.sInf_mem h_nonempty
    simpa [S, renewalProcess_eq_sInf W h_first_arrival h_arrival_tendsto] using hmem
  have hlower :
      arrivalTime W (renewalProcess W t ω) ω ≤ t := by
    -- Proof comment: if the lower endpoint were already above `t`, then the predecessor index
    -- would also belong to the defining set, contradicting minimality of the `Nat.sInf`.
    rcases hcount : renewalProcess W t ω with _ | n
    · have ht_nonneg : 0 ≤ (t : ℝ) := t.2
      simpa [arrivalTime_zero] using ht_nonneg
    · by_contra hnot
      have hpred_mem : n ∈ S := by
        have hlt : t < arrivalTime W (n + 1) ω := lt_of_not_ge hnot
        exact hlt
      have hsInf_le : sInf S ≤ n := Nat.sInf_le hpred_mem
      have hsInf_eq : sInf S = n + 1 := by
        calc
          sInf S = renewalProcess W t ω := by
            simpa [S] using
              (renewalProcess_eq_sInf W h_first_arrival h_arrival_tendsto).symm
          _ = n + 1 := hcount
      have : ¬ sInf S ≤ n := by
        rw [hsInf_eq]
        exact Nat.not_succ_le_self n
      exact this hsInf_le
  exact ⟨hlower, hupper⟩

/-- On a sample path whose first arrival is strictly after `0`, the renewal counting process starts
from `0`. -/
theorem renewalProcess_zero_of_pos
    (W : ℕ → Ω → ℝ) (ω : Ω)
    (h_first_arrival : 0 < arrivalTime W 1 ω) :
    renewalProcess W 0 ω = 0 := by
  by_cases h_good :
      0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
  · have hraw_zero : renewalCount W 0 ω = 0 := by
      -- Proof comment: the first arrival occurs after time `0`, so the defining set already
      -- contains `0`.
      rw [renewalCount, Nat.sInf_eq_zero]
      exact Or.inl (by simpa using h_first_arrival)
    rw [renewalProcess, dite_eq_left h_good]
    exact hraw_zero
  · -- Proof comment: off the genuine-path branch, the public process is reset to zero by
    -- definition.
    rw [renewalProcess, dite_eq_right h_good]

/-- On a genuine renewal path, the counting process is monotone in time.
-/
theorem renewalProcess_mono_of_tendsto
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    Monotone (fun t : NNReal ↦ renewalProcess W t ω) := by
  classical
  intro s t hst
  by_cases h_good :
      0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
  · let S : NNReal → Set ℕ := fun u ↦ {n : ℕ | u < arrivalTime W (n + 1) ω}
    have h_nonempty : ∀ u : NNReal, (S u).Nonempty := by
      intro u
      obtain ⟨N, hN⟩ := (tendsto_atTop.1 h_arrival_tendsto ((u : ℝ) + 1)).exists
      have hN_pos : 0 < N := by
        by_contra hN_zero
        have hu_nonneg : 0 ≤ (u : ℝ) := u.2
        have hN_eq_zero : N = 0 := Nat.eq_zero_of_not_pos hN_zero
        have hle_zero : (u : ℝ) + 1 ≤ 0 := by
          simpa [hN_eq_zero, arrivalTime] using hN
        linarith
      refine ⟨N - 1, ?_⟩
      have hlt : (u : ℝ) < arrivalTime W N ω := by
        have hle : (u : ℝ) + 1 ≤ arrivalTime W N ω := hN
        linarith
      have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN_pos)
      exact (show (u : ℝ) < arrivalTime W ((N - 1) + 1) ω by simpa [hpred] using hlt)
    have ht_mem : sInf (S t) ∈ S s := by
      have hsInf_mem : sInf (S t) ∈ S t := Nat.sInf_mem (h_nonempty t)
      have hsInf_lt : t < arrivalTime W (sInf (S t) + 1) ω := hsInf_mem
      have hst_real : (s : ℝ) ≤ t := hst
      exact lt_of_le_of_lt hst_real hsInf_lt
    -- Proof comment: the witnessing index for time `t` still lies in the strict-inequality set
    -- for every earlier time `s`.
    change renewalProcess W s ω ≤ renewalProcess W t ω
    have hs_eq :
        renewalProcess W s ω = renewalCount W s ω :=
      renewalProcess_eq_renewalCount W h_good.1 h_good.2
    have ht_eq :
        renewalProcess W t ω = renewalCount W t ω :=
      renewalProcess_eq_renewalCount W h_good.1 h_good.2
    rw [hs_eq, ht_eq, renewalCount, renewalCount]
    exact Nat.sInf_le ht_mem
  · change
      (if 0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop then
          renewalCount W s ω
        else 0) ≤
        (if 0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop then
          renewalCount W t ω
        else 0)
    have h_bad0 : ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
      intro h
      apply h_good
      simpa [arrivalTime_succ, arrivalTime_zero] using h
    simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, h_bad0]

/-- On a genuine renewal path, the counting process equals `n` exactly on
the strip `T_n ≤ t < T_(n+1)`. -/
theorem renewalProcess_eq_iff_arrival_strip
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω} {n : ℕ}
    (h_arrival_strict : StrictMono (fun m ↦ arrivalTime W m ω))
    (h_arrival_tendsto : Tendsto (fun m ↦ arrivalTime W m ω) atTop atTop) :
    renewalProcess W t ω = n ↔
      arrivalTime W n ω ≤ t ∧ t < arrivalTime W (n + 1) ω := by
  have h_first_arrival : 0 < arrivalTime W 1 ω := by
    -- Proof comment: strict growth from `0` to `1` forces the first arrival time to be positive.
    simpa [arrivalTime_zero] using h_arrival_strict (show 0 < 1 by omega)
  constructor
  · intro hN
    -- Proof comment: apply the strip characterization to the actual renewal count and rewrite
    -- using the prescribed value `n`.
    have h_spec :
        arrivalTime W (renewalProcess W t ω) ω ≤ t ∧
          t < arrivalTime W (renewalProcess W t ω + 1) ω :=
      renewalProcess_spec W h_first_arrival h_arrival_tendsto
    simpa [hN] using
      h_spec
  · intro hn_strip
    let N := renewalProcess W t ω
    have hN_strip :
        arrivalTime W N ω ≤ t ∧ t < arrivalTime W (N + 1) ω :=
      renewalProcess_spec W h_first_arrival h_arrival_tendsto
    have hN_le_n : N ≤ n := by
      by_contra hnot
      have hn_lt : n < N := Nat.lt_of_not_ge hnot
      have hstep : n + 1 ≤ N := Nat.succ_le_of_lt hn_lt
      exact not_lt_of_ge (le_trans (h_arrival_strict.monotone hstep) hN_strip.1) hn_strip.2
    have hn_le_N : n ≤ N := by
      by_contra hnot
      have hN_lt : N < n := Nat.lt_of_not_ge hnot
      have hstep : N + 1 ≤ n := Nat.succ_le_of_lt hN_lt
      exact not_lt_of_ge (le_trans (h_arrival_strict.monotone hstep) hn_strip.1) hN_strip.2
    exact le_antisymm hN_le_n hn_le_N

/-- For a monotone `ℕ`-valued path started at `0`, prescribing all
adjacent increments is equivalent to prescribing all endpoint values by cumulative sums. -/
private theorem nat_increment_event_iff_endpoint_counts
    {X k : ℕ → ℕ} (hX0 : X 0 = 0) (hXmono : Monotone X) :
    (∀ i, X (i + 1) - X i = k i) ↔ ∀ j, X j = ∑ i ∈ Finset.range j, k i := by
  constructor
  · intro hk
    intro j
    induction j with
    | zero =>
        -- Proof comment: the endpoint count at `0` is the prescribed zero anchor.
        simp [hX0]
    | succ j ih =>
        -- Proof comment: recover the next endpoint by adding the prescribed increment to the
        -- previous cumulative count.
        rw [Finset.sum_range_succ, ← ih]
        have hle : X j ≤ X (j + 1) := hXmono (Nat.le_succ j)
        have hstep : X (j + 1) = k j + X j := by
          exact (Nat.sub_eq_iff_eq_add hle).1 (hk j)
        rw [hstep, add_comm]
  · intro hX
    intro i
    -- Proof comment: consecutive cumulative sums differ by exactly the next increment.
    rw [hX (i + 1), hX i, Finset.sum_range_succ]
    omega

/-- Along a zero-anchored monotone time grid on a genuine renewal path,
prescribing the increment vector is equivalent to prescribing the endpoint counts by cumulative
sums. -/
theorem renewalProcess_increment_event_iff_endpoint_counts_zero_anchored
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {u : ℕ → NNReal} (hu0 : u 0 = 0) (hu : Monotone u) (k : ℕ → ℕ) :
    (∀ i, renewalProcess W (u (i + 1)) ω - renewalProcess W (u i) ω = k i) ↔
      ∀ j, renewalProcess W (u j) ω = ∑ i ∈ Finset.range j, k i := by
  have h_first_arrival : 0 < arrivalTime W 1 ω := by
    -- Proof comment: strict growth gives the genuine-path start condition `T_1 > 0`.
    simpa [arrivalTime_zero] using h_arrival_strict (show 0 < 1 by omega)
  have hX0 : renewalProcess W (u 0) ω = 0 := by
    simpa [hu0] using renewalProcess_zero_of_pos W ω h_first_arrival
  have hXmono : Monotone fun j : ℕ ↦ renewalProcess W (u j) ω := by
    intro i j hij
    exact renewalProcess_mono_of_tendsto W h_arrival_tendsto (hu hij)
  -- Proof comment: apply the abstract cumulative-sum equivalence to the sampled endpoint path
  -- `j ↦ N_(u j)(ω)`.
  simpa using
    (nat_increment_event_iff_endpoint_counts hX0 hXmono)

/-- Along a genuine renewal path, endpoint counts are equivalent to the
corresponding arrival-time strip conditions. -/
theorem renewalProcess_endpoint_counts_iff_arrival_strips
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    (u : ℕ → NNReal) (K : ℕ → ℕ) :
    (∀ j, renewalProcess W (u j) ω = K j) ↔
      ∀ j, arrivalTime W (K j) ω ≤ u j ∧ u j < arrivalTime W (K j + 1) ω := by
  constructor
  · intro hK j
    -- Proof comment: rewrite each prescribed endpoint count through the strip characterization.
    have h_strip :
        renewalProcess W (u j) ω = K j ↔
          arrivalTime W (K j) ω ≤ u j ∧ u j < arrivalTime W (K j + 1) ω :=
      renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto
    simpa [hK j] using h_strip.1 (hK j)
  · intro hK j
    -- Proof comment: conversely, each strip condition pins down the corresponding endpoint count.
    have h_strip :
        renewalProcess W (u j) ω = K j ↔
          arrivalTime W (K j) ω ≤ u j ∧ u j < arrivalTime W (K j + 1) ω :=
      renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto
    exact h_strip.2 (hK j)

/-- On a finite zero-anchored monotone grid and a strictly increasing divergent arrival path,
the increment prescription is equivalent to cumulative endpoint counts. -/
theorem renewalProcess_finGrid_iff_endpoint_counts
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {m : ℕ} {u : Fin (m + 1) → NNReal} (hu0 : u 0 = 0) (hu : Monotone u) (k : Fin m → ℕ) :
    (∀ i : Fin m,
        renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω = k i) ↔
      ∀ j : Fin (m + 1),
        renewalProcess W (u j) ω =
          ∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0 := by
  let uNat : ℕ → NNReal := fun n ↦ u ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩
  let kNat : ℕ → ℕ := fun n ↦ if hn : n < m then k ⟨n, hn⟩ else 0
  have huNat0 : uNat 0 = 0 := by
    -- Proof comment: the constant extension still starts at the zero anchor of the finite grid.
    simpa [uNat, hu0]
  have huNat : Monotone uNat := by
    -- Proof comment: the extension is `u` composed with `n ↦ min n m`, so monotonicity is
    -- inherited from the original finite grid.
    intro a b hab
    have hmin : min a m ≤ min b m := by
      omega
    exact hu (show (⟨min a m, Nat.lt_succ_of_le (Nat.min_le_right a m)⟩ : Fin (m + 1)) ≤
        ⟨min b m, Nat.lt_succ_of_le (Nat.min_le_right b m)⟩ by
      exact hmin)
  constructor
  · intro hinc
    have hincNat :
        ∀ i : ℕ,
          renewalProcess W (uNat (i + 1)) ω - renewalProcess W (uNat i) ω =
            kNat i := by
      intro i
      by_cases hi : i < m
      · have hi_le : i ≤ m := Nat.le_of_lt hi
        have hi_succ_le : i + 1 ≤ m := by
          omega
        -- Proof comment: before the last grid cell, the constant extension agrees verbatim with
        -- the original finite grid.
        simpa [uNat, kNat, hi, Nat.min_eq_left hi_le, Nat.min_eq_left hi_succ_le] using
          hinc ⟨i, hi⟩
      · have hm_le : m ≤ i := Nat.le_of_not_gt hi
        have hconst :
            renewalProcess W (uNat (i + 1)) ω =
              renewalProcess W (uNat i) ω := by
          -- Proof comment: after the last finite grid point, the extension is constant, so every
          -- further increment is deterministically zero.
          simp [uNat, Nat.min_eq_right hm_le,
            Nat.min_eq_right (le_trans hm_le (Nat.le_succ i))]
        simp [kNat, hi, hconst]
    have hendpointNat :
        ∀ j : ℕ, renewalProcess W (uNat j) ω = ∑ i ∈ Finset.range j, kNat i :=
      (renewalProcess_increment_event_iff_endpoint_counts_zero_anchored
        W h_arrival_strict h_arrival_tendsto huNat0 huNat kNat).1 hincNat
    intro j
    -- Proof comment: on the original finite grid indices, the constant extension recovers the
    -- desired cumulative-count formula unchanged.
    have hmin : min j.1 m = j.1 := by
      omega
    simpa [uNat, kNat, hmin] using hendpointNat j.1
  · intro hcount
    intro i
    have hi_mono :
        renewalProcess W (u i.castSucc) ω ≤ renewalProcess W (u i.succ) ω :=
      renewalProcess_mono_of_tendsto W h_arrival_tendsto (hu (show i.castSucc ≤ i.succ by
        exact Nat.le_succ i.1))
    have hi_prev :
        renewalProcess W (u i.castSucc) ω =
          ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 :=
      hcount i.castSucc
    have hi_next :
        renewalProcess W (u i.succ) ω =
          k i + ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 := by
      -- Proof comment: the next cumulative count adds exactly the current increment label `k i`.
      simpa [Finset.sum_range_succ, kNat, i.2, add_assoc, add_left_comm, add_comm] using
        hcount i.succ
    have hsum :
        renewalProcess W (u i.succ) ω =
          k i + renewalProcess W (u i.castSucc) ω := by
      calc
        renewalProcess W (u i.succ) ω
            = k i + ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 := hi_next
        _ = k i + renewalProcess W (u i.castSucc) ω := by
              rw [hi_prev]
    -- Proof comment: subtract the previous endpoint count from the next cumulative count.
    exact (Nat.sub_eq_iff_eq_add hi_mono).2 hsum

/-- The finite increment event on a zero-anchored monotone grid is
equivalent to the corresponding cumulative arrival-strip conditions with the cumulative counts
`∑_{i < j} k_i`. -/
theorem renewalProcess_finGrid_iff_arrival_strips
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {m : ℕ} {u : Fin (m + 1) → NNReal} (hu0 : u 0 = 0) (hu : Monotone u) (k : Fin m → ℕ) :
    (∀ i : Fin m,
        renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω = k i) ↔
      ∀ j : Fin (m + 1),
        arrivalTime W (∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0) ω ≤ u j ∧
          u j <
            arrivalTime W
              ((∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0) + 1) ω := by
  have hcount :=
    renewalProcess_finGrid_iff_endpoint_counts
      W h_arrival_strict h_arrival_tendsto hu0 hu k
  constructor
  · intro hinc
    have hcount' := hcount.1 hinc
    intro j
    -- Proof comment: once the endpoint count is known, the strip theorem identifies the matching
    -- arrival interval at that grid time.
    exact (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).1
      (hcount' j)
  · intro hstrip
    have hcount' :
        ∀ j : Fin (m + 1),
          renewalProcess W (u j) ω =
            ∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0 := by
      intro j
      -- Proof comment: each strip condition pins down the endpoint count uniquely.
      exact (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).2
        (hstrip j)
    exact hcount.2 hcount'

/-- On a genuine renewal path, fixing the count at time `s` and the
increment over `[s,t]` is equivalent to prescribing the two textbook arrival strips at `s` and
`t`. -/
theorem renewalProcess_two_time_iff_arrival_strips
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {s t : NNReal} (hst : s ≤ t) {k l : ℕ} :
    (renewalProcess W s ω = k ∧
        renewalProcess W t ω - renewalProcess W s ω = l) ↔
      (arrivalTime W k ω ≤ s ∧
        s < arrivalTime W (k + 1) ω ∧
        arrivalTime W (k + l) ω ≤ t ∧
        t < arrivalTime W (k + l + 1) ω) := by
  constructor
  · rintro ⟨hs_count, hinc⟩
    have hs_strip :
        arrivalTime W k ω ≤ s ∧ s < arrivalTime W (k + 1) ω :=
      (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).1 hs_count
    have ht_count : renewalProcess W t ω = k + l := by
      have hmono : renewalProcess W s ω ≤ renewalProcess W t ω :=
        renewalProcess_mono_of_tendsto W h_arrival_tendsto hst
      have hsum : renewalProcess W t ω = l + renewalProcess W s ω :=
        (Nat.sub_eq_iff_eq_add hmono).1 hinc
      simpa [hs_count, add_assoc, add_comm, add_left_comm] using hsum
    have ht_strip :
        arrivalTime W (k + l) ω ≤ t ∧ t < arrivalTime W (k + l + 1) ω :=
      (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).1 ht_count
    -- Proof comment: specifying `N_s = k` and the increment `N_t - N_s = l` is exactly the same
    -- as specifying the two endpoint strips for counts `k` and `k + l`.
    exact ⟨hs_strip.1, hs_strip.2, ht_strip.1, ht_strip.2⟩
  · rintro ⟨hs_lower, hs_upper, ht_lower, ht_upper⟩
    have hs_count :
        renewalProcess W s ω = k :=
      (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).2
        ⟨hs_lower, hs_upper⟩
    have ht_count :
        renewalProcess W t ω = k + l :=
      (renewalProcess_eq_iff_arrival_strip W h_arrival_strict h_arrival_tendsto).2
        ⟨ht_lower, ht_upper⟩
    -- Proof comment: once the two endpoint counts are fixed, the increment is their difference.
    refine ⟨hs_count, ?_⟩
    omega

/-- After fixing the count `N_s = k`, the increment over `[s,t]` is
equivalent to a strip condition for the contiguous block of interarrivals starting at `k`,
measured relative to the `k`th arrival time `T_k`. This is the correct block rewrite for the
textbook event; the threshold is `(t - T_k)`, not merely `(t - s)`. -/
theorem renewalProcess_two_time_iff_relative_block_strip
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {s t : NNReal} (hst : s ≤ t) {k l : ℕ} :
    (renewalProcess W s ω = k ∧
        renewalProcess W t ω - renewalProcess W s ω = l) ↔
      (arrivalTime W k ω ≤ s ∧
        s < arrivalTime W (k + 1) ω ∧
        (∑ i ∈ Finset.range l, W (k + i) ω) ≤ (t : ℝ) - arrivalTime W k ω ∧
        (t : ℝ) - arrivalTime W k ω <
          ∑ i ∈ Finset.range (l + 1), W (k + i) ω) := by
  constructor
  · intro hinc
    have h_strip :
        (renewalProcess W s ω = k ∧
            renewalProcess W t ω - renewalProcess W s ω = l) ↔
          (arrivalTime W k ω ≤ s ∧
            s < arrivalTime W (k + 1) ω ∧
            arrivalTime W (k + l) ω ≤ t ∧
            t < arrivalTime W (k + l + 1) ω) :=
      renewalProcess_two_time_iff_arrival_strips W h_arrival_strict h_arrival_tendsto hst
    rcases
      h_strip.1 hinc with
      ⟨hs_lower, hs_upper, ht_lower, ht_upper⟩
    have hblock_lower :
        (∑ i ∈ Finset.range l, W (k + i) ω) ≤ (t : ℝ) - arrivalTime W k ω := by
      have hrewrite : arrivalTime W (k + l) ω =
          arrivalTime W k ω + ∑ i ∈ Finset.range l, W (k + i) ω := arrivalTime_add W k l ω
      linarith
    have hblock_upper :
        (t : ℝ) - arrivalTime W k ω < ∑ i ∈ Finset.range (l + 1), W (k + i) ω := by
      have hrewrite :
          arrivalTime W (k + l + 1) ω =
            arrivalTime W k ω + ∑ i ∈ Finset.range (l + 1), W (k + i) ω := by
        simpa [Nat.add_assoc] using arrivalTime_add W k (l + 1) ω
      linarith
    -- Proof comment: rewrite the second strip relative to the `k`th arrival using the block-sum
    -- decomposition `T_(k+m) = T_k + Σ_{i< m} W_(k+i)`.
    exact ⟨hs_lower, hs_upper, hblock_lower, hblock_upper⟩
  · rintro ⟨hs_lower, hs_upper, hblock_lower, hblock_upper⟩
    have h_strip :
        (renewalProcess W s ω = k ∧
            renewalProcess W t ω - renewalProcess W s ω = l) ↔
          (arrivalTime W k ω ≤ s ∧
            s < arrivalTime W (k + 1) ω ∧
            arrivalTime W (k + l) ω ≤ t ∧
            t < arrivalTime W (k + l + 1) ω) :=
      renewalProcess_two_time_iff_arrival_strips W h_arrival_strict h_arrival_tendsto hst
    have ht_lower : arrivalTime W (k + l) ω ≤ t := by
      have hrewrite : arrivalTime W (k + l) ω =
          arrivalTime W k ω + ∑ i ∈ Finset.range l, W (k + i) ω := arrivalTime_add W k l ω
      linarith
    have ht_upper : t < arrivalTime W (k + l + 1) ω := by
      have hrewrite :
          arrivalTime W (k + l + 1) ω =
            arrivalTime W k ω + ∑ i ∈ Finset.range (l + 1), W (k + i) ω := by
        simpa [Nat.add_assoc] using arrivalTime_add W k (l + 1) ω
      linarith
    -- Proof comment: after reconstructing the second strip from the relative block inequalities,
    -- appeal to the already established two-time strip equivalence.
    exact h_strip.2 ⟨hs_lower, hs_upper, ht_lower, ht_upper⟩

/-- Each finite arrival time `arrivalTime W n` is measurable once the
interarrival coordinates are measurable. -/
theorem arrivalTime_measurable [MeasurableSpace Ω]
    (W : ℕ → Ω → ℝ) (hW_meas : ∀ n, Measurable (W n)) (n : ℕ) :
    Measurable (arrivalTime W n) := by
  -- Proof comment: build the partial sums inductively using `arrivalTime_succ`.
  induction n with
  | zero =>
      simpa [arrivalTime] using (measurable_zero : Measurable (0 : Ω → ℝ))
  | succ n ih =>
      simpa [arrivalTime_succ] using ih.add (hW_meas n)

/-- If the arrival times tend to `∞`, then the defining set for the raw
renewal count is nonempty. -/
private theorem rawRenewalDefiningSet_nonempty_of_tendsto
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω}
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) :
    ({n : ℕ | t < arrivalTime W (n + 1) ω} : Set ℕ).Nonempty := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 h_arrival_tendsto) ((t : ℝ) + 1)
  have hN_pos : 0 < N := by
    by_contra hN_zero
    have hN_eq_zero : N = 0 := Nat.eq_zero_of_not_pos hN_zero
    have ht_nonneg : 0 ≤ (t : ℝ) := t.2
    have hle_zero : (t : ℝ) + 1 ≤ 0 := by
      simpa [hN_eq_zero, arrivalTime_zero] using hN N (le_refl N)
    linarith
  refine ⟨N - 1, ?_⟩
  have hlt : (t : ℝ) < arrivalTime W N ω := by
    have hle : (t : ℝ) + 1 ≤ arrivalTime W N ω := hN N (le_refl N)
    linarith
  have hpred : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN_pos)
  exact (show (t : ℝ) < arrivalTime W ((N - 1) + 1) ω by simpa [hpred] using hlt)

/-- Once the raw renewal defining set is nonempty, the value of
`renewalCount W t ω` is exactly the first index whose next arrival time exceeds `t`.
-/
private theorem renewalCount_eq_iff_first_hit
    (W : ℕ → Ω → ℝ) {t : NNReal} {ω : Ω} {n : ℕ}
    (h_nonempty : ({m : ℕ | t < arrivalTime W (m + 1) ω} : Set ℕ).Nonempty) :
    renewalCount W t ω = n ↔
      (∀ m < n, arrivalTime W (m + 1) ω ≤ t) ∧ t < arrivalTime W (n + 1) ω := by
  let S : Set ℕ := {m : ℕ | t < arrivalTime W (m + 1) ω}
  have hS_nonempty : S.Nonempty := by
    simpa [S] using h_nonempty
  have hsInf_mem : sInf S ∈ S := Nat.sInf_mem hS_nonempty
  constructor
  · intro hraw
    have hsInf_eq : sInf S = n := by
      simpa [S, renewalCount] using hraw
    have hn_mem : n ∈ S := by
      simpa [hsInf_eq] using hsInf_mem
    refine ⟨?_, hn_mem⟩
    intro m hm
    by_contra hm_bad
    have hm_mem : m ∈ S := by
      exact lt_of_not_ge hm_bad
    have hsInf_le : sInf S ≤ m := Nat.sInf_le hm_mem
    have hsInf_eq : sInf S = n := by
      simpa [S, renewalCount] using hraw
    exact (Nat.not_le_of_gt hm) (hsInf_eq ▸ hsInf_le)
  · rintro ⟨h_before, hn_mem⟩
    have hsInf_le : sInf S ≤ n := Nat.sInf_le hn_mem
    have hn_le : n ≤ sInf S := by
      by_contra hn_lt
      have hsInf_lt : sInf S < n := Nat.lt_of_not_ge hn_lt
      exact (not_le_of_gt hsInf_mem) (h_before (sInf S) hsInf_lt)
    exact by
      simpa [S, renewalCount] using le_antisymm hsInf_le hn_le

/-- The event that the arrival times diverge to `∞` is measurable. -/
private theorem measurableSet_arrivalTime_tendsto [MeasurableSpace Ω]
    (W : ℕ → Ω → ℝ) (hW_meas : ∀ n, Measurable (W n)) :
    MeasurableSet {ω | Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop} := by
  let A : ℕ → Ω → Prop := fun m ω ↦ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (m : ℝ) ≤ arrivalTime W n ω
  have hA_meas : ∀ m : ℕ, MeasurableSet {ω | A m ω} := by
    intro m
    have h_tail_meas :
        ∀ N : ℕ, MeasurableSet {ω | ∀ n : ℕ, N ≤ n → (m : ℝ) ≤ arrivalTime W n ω} := by
      intro N
      let B : ℕ → Set Ω := fun n ↦
        if hN : N ≤ n then {ω | (m : ℝ) ≤ arrivalTime W n ω} else Set.univ
      have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := by
        intro n
        by_cases hN : N ≤ n
        · simpa [B, hN, Set.preimage] using
            (arrivalTime_measurable W hW_meas n) measurableSet_Ici
        · simp [B, hN]
      have hEq :
          {ω | ∀ n : ℕ, N ≤ n → (m : ℝ) ≤ arrivalTime W n ω} = ⋂ n : ℕ, B n := by
        ext ω
        constructor
        · intro hω
          refine Set.mem_iInter.2 fun n ↦ ?_
          by_cases hN : N ≤ n
          · simpa [B, hN] using hω n hN
          · simp [B, hN]
        · intro hω n hN
          have hn_mem : ω ∈ B n := Set.mem_iInter.1 hω n
          simpa [B, hN] using hn_mem
      rw [hEq]
      exact MeasurableSet.iInter hB_meas
    have hEq :
        {ω | A m ω} =
          ⋃ N : ℕ, {ω | ∀ n : ℕ, N ≤ n → (m : ℝ) ≤ arrivalTime W n ω} := by
      ext ω
      simp [A]
    rw [hEq]
    exact MeasurableSet.iUnion h_tail_meas
  have hEq :
      {ω | Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop} = ⋂ m : ℕ, {ω | A m ω} := by
    ext ω
    have htendsto_nat :
        Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop ↔
          ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (m : ℝ) ≤ arrivalTime W n ω := by
      rw [tendsto_atTop_atTop]
      constructor
      · intro h m
        rcases h (m : ℝ) with ⟨N, hN⟩
        exact ⟨N, hN⟩
      · intro h b
        obtain ⟨m, hm⟩ := exists_nat_ge b
        rcases h m with ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ le_trans hm (hN n hn)⟩
    simp [A, htendsto_nat]
  rw [hEq]
  exact MeasurableSet.iInter hA_meas

/-- Each coordinate of the public renewal counting process is measurable
once the interarrival coordinates are measurable. -/
theorem renewalProcess_measurable [MeasurableSpace Ω]
    (W : ℕ → Ω → ℝ) (hW_meas : ∀ n, Measurable (W n)) (t : NNReal) :
    Measurable (renewalProcess W t) := by
  classical
  let Good : Set Ω :=
    {ω |
      0 < arrivalTime W 1 ω ∧
        Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop}
  have hGood_meas : MeasurableSet Good := by
    -- Proof comment: the good-path predicate is the intersection of the measurable first-arrival
    -- positivity event and the measurable divergence event.
    have hFirst_meas : MeasurableSet {ω | 0 < arrivalTime W 1 ω} := by
      exact (arrivalTime_measurable W hW_meas 1) measurableSet_Ioi
    change MeasurableSet {ω |
      0 < arrivalTime W 1 ω ∧
        Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop}
    exact hFirst_meas.inter (measurableSet_arrivalTime_tendsto W hW_meas)
  refine measurable_to_countable' ?_
  intro n
  let Before : Set Ω := {ω | ∀ m < n, arrivalTime W (m + 1) ω ≤ t}
  have hBefore_meas : MeasurableSet Before := by
    let C : Fin n → Set Ω := fun i ↦ {ω | arrivalTime W (i.1 + 1) ω ≤ t}
    have hC_meas : ∀ i : Fin n, MeasurableSet (C i) := by
      intro i
      simpa [C, Set.preimage] using
        (arrivalTime_measurable W hW_meas (i.1 + 1)) measurableSet_Iic
    have hEq : Before = ⋂ i : Fin n, C i := by
      ext ω
      constructor
      · intro hω
        exact Set.mem_iInter.2 fun i ↦ hω i.1 i.2
      · intro hω m hm
        exact Set.mem_iInter.1 hω ⟨m, hm⟩
    rw [hEq]
    exact MeasurableSet.iInter hC_meas
  let Hit : Set Ω := {ω | t < arrivalTime W (n + 1) ω}
  have hHit_meas : MeasurableSet Hit := by
    -- Proof comment: the terminal strict inequality is measurable as a coordinate preimage of
    -- `Set.Ioi t`.
    simpa [Hit, Set.preimage] using
      (arrivalTime_measurable W hW_meas (n + 1)) measurableSet_Ioi
  let FirstHit : Set Ω := Before ∩ Hit
  have hFirstHit_meas : MeasurableSet FirstHit := hBefore_meas.inter hHit_meas
  by_cases hn : n = 0
  · subst hn
    have hEq :
        renewalProcess W t ⁻¹' ({0} : Set ℕ) = Goodᶜ ∪ (Good ∩ FirstHit) := by
      ext ω
      constructor
      · intro hω
        have hω0 : renewalProcess W t ω = 0 := by
          simpa using hω
        by_cases hgood : ω ∈ Good
        · right
          have hgood' :
              0 < arrivalTime W 1 ω ∧
                Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
            simpa [Good] using hgood
          have h_nonempty :
              ({m : ℕ | t < arrivalTime W (m + 1) ω} : Set ℕ).Nonempty :=
            rawRenewalDefiningSet_nonempty_of_tendsto W hgood'.2
          have hraw : renewalCount W t ω = 0 := by
            rw [← renewalProcess_eq_renewalCount W hgood'.1 hgood'.2]
            exact hω0
          exact ⟨hgood, (renewalCount_eq_iff_first_hit W h_nonempty).1 hraw⟩
        · exact Or.inl hgood
      · rintro (hbad | ⟨hgood, hfirst⟩)
        · have hbad' :
            ¬ (0 < arrivalTime W 1 ω ∧
                Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
            simpa [Good] using hbad
          have hbad'' :
              ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
            simpa [arrivalTime_succ, arrivalTime_zero] using hbad'
          simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad'']
        · have hgood' :
              0 < arrivalTime W 1 ω ∧
                Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
            simpa [Good] using hgood
          have h_nonempty :
              ({m : ℕ | t < arrivalTime W (m + 1) ω} : Set ℕ).Nonempty :=
            rawRenewalDefiningSet_nonempty_of_tendsto W hgood'.2
          have hraw : renewalCount W t ω = 0 :=
            (renewalCount_eq_iff_first_hit W h_nonempty).2 hfirst
          have hcount : renewalProcess W t ω = 0 := by
            rw [renewalProcess_eq_renewalCount W hgood'.1 hgood'.2]
            exact hraw
          simpa [hcount]
    rw [hEq]
    exact hGood_meas.compl.union (hGood_meas.inter hFirstHit_meas)
  · have hEq : renewalProcess W t ⁻¹' ({n} : Set ℕ) = Good ∩ FirstHit := by
      ext ω
      constructor
      · intro hω
        have hωn : renewalProcess W t ω = n := by
          simpa using hω
        have hgood : ω ∈ Good := by
          by_contra hbad
          have hbad' :
              ¬ (0 < arrivalTime W 1 ω ∧
                  Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
            simpa [Good] using hbad
          have hzero : renewalProcess W t ω = 0 := by
            have hbad'' :
                ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
              simpa [arrivalTime_succ, arrivalTime_zero] using hbad'
            simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad'']
          exact hn (hωn.symm.trans hzero)
        have hgood' :
            0 < arrivalTime W 1 ω ∧
              Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
          simpa [Good] using hgood
        have h_nonempty :
            ({m : ℕ | t < arrivalTime W (m + 1) ω} : Set ℕ).Nonempty :=
          rawRenewalDefiningSet_nonempty_of_tendsto W hgood'.2
        have hraw : renewalCount W t ω = n := by
          rw [← renewalProcess_eq_renewalCount W hgood'.1 hgood'.2]
          exact hωn
        exact ⟨hgood, (renewalCount_eq_iff_first_hit W h_nonempty).1 hraw⟩
      · rintro ⟨hgood, hfirst⟩
        have hgood' :
            0 < arrivalTime W 1 ω ∧
              Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
          simpa [Good] using hgood
        have h_nonempty :
            ({m : ℕ | t < arrivalTime W (m + 1) ω} : Set ℕ).Nonempty :=
          rawRenewalDefiningSet_nonempty_of_tendsto W hgood'.2
        have hraw : renewalCount W t ω = n :=
          (renewalCount_eq_iff_first_hit W h_nonempty).2 hfirst
        have hcount : renewalProcess W t ω = n := by
          rw [renewalProcess_eq_renewalCount W hgood'.1 hgood'.2]
          exact hraw
        simpa [hcount]
    rw [hEq]
    exact hGood_meas.inter hFirstHit_meas

/-- Under measurable interarrivals, the public renewal counting process
is a stochastic process. -/
theorem renewalProcess_isStochasticProcess [MeasurableSpace Ω]
    (W : ℕ → Ω → ℝ) (hW_meas : ∀ n, Measurable (W n)) :
    IsStochasticProcess (renewalProcess W) := by
  -- Proof comment: the stochastic-process interface is exactly coordinatewise measurability.
  intro t
  exact renewalProcess_measurable W hW_meas t

/-- The public renewal counting process starts at `0` on every sample
path. -/
theorem renewalProcess_zero (W : ℕ → Ω → ℝ) :
    renewalProcess W 0 = 0 := by
  funext ω
  change renewalProcess W 0 ω = (0 : ℕ)
  by_cases hgood :
      0 < arrivalTime W 1 ω ∧
        Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
  · exact renewalProcess_zero_of_pos W ω hgood.1
  · have hbad :
        ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
      simpa [arrivalTime_succ, arrivalTime_zero] using hgood
    simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad]

/-- The public renewal counting process is monotone in time on every
sample path. -/
theorem renewalProcess_monotone (W : ℕ → Ω → ℝ) :
    Monotone (renewalProcess W) := by
  intro s t hst ω
  by_cases h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
  · exact renewalProcess_mono_of_tendsto W h_arrival_tendsto hst
  · have hbad :
        ¬ (0 < arrivalTime W 1 ω ∧
            Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
      intro hgood
      exact h_arrival_tendsto hgood.2
    have hs_zero : renewalProcess W s ω = 0 := by
      have hbad' :
          ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
        simpa [arrivalTime_succ, arrivalTime_zero] using hbad
      simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad']
    have ht_zero : renewalProcess W t ω = 0 := by
      have hbad' :
          ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
        simpa [arrivalTime_succ, arrivalTime_zero] using hbad
      simp [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad']
    rw [hs_zero, ht_zero]

/-- On every sample path, a finite zero-anchored monotone grid has prescribed renewal-process
increments exactly when its endpoint counts are the corresponding cumulative sums. -/
private theorem renewalIncrementFinGrid_iff_endpointCounts_public
    (W : ℕ → Ω → ℝ) {ω : Ω}
    {m : ℕ} {u : Fin (m + 1) → NNReal} (hu0 : u 0 = 0) (hu : Monotone u) (k : Fin m → ℕ) :
    (∀ i : Fin m,
        renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω = k i) ↔
      ∀ j : Fin (m + 1),
        renewalProcess W (u j) ω =
          ∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0 := by
  let uNat : ℕ → NNReal := fun n ↦ u ⟨min n m, Nat.lt_succ_of_le (Nat.min_le_right n m)⟩
  let kNat : ℕ → ℕ := fun n ↦ if hn : n < m then k ⟨n, hn⟩ else 0
  have huNat0 : uNat 0 = 0 := by
    -- Proof comment: the constant extension of the finite grid preserves the zero anchor.
    simpa [uNat, hu0]
  have huNat : Monotone uNat := by
    -- Proof comment: the extension is `u` composed with `n ↦ min n m`, so monotonicity is
    -- inherited from the original finite grid.
    intro a b hab
    have hmin : min a m ≤ min b m := by
      omega
    exact hu (show (⟨min a m, Nat.lt_succ_of_le (Nat.min_le_right a m)⟩ : Fin (m + 1)) ≤
        ⟨min b m, Nat.lt_succ_of_le (Nat.min_le_right b m)⟩ by
      exact hmin)
  constructor
  · intro hinc
    have hX0 : renewalProcess W (uNat 0) ω = 0 := by
      -- Proof comment: the public representative starts from `0` on every sample path.
      simpa [uNat, hu0] using congrFun (renewalProcess_zero W) ω
    have hXmono : Monotone (fun j : ℕ ↦ renewalProcess W (uNat j) ω) := by
      -- Proof comment: the constant grid extension preserves time monotonicity of the public
      -- counting process.
      intro a b hab
      exact renewalProcess_monotone W (huNat hab) ω
    have hincNat :
        ∀ i : ℕ,
          renewalProcess W (uNat (i + 1)) ω - renewalProcess W (uNat i) ω =
            kNat i := by
      intro i
      by_cases hi : i < m
      · have hi_le : i ≤ m := Nat.le_of_lt hi
        have hi_succ_le : i + 1 ≤ m := by
          omega
        -- Proof comment: before the last grid point, the extension agrees verbatim with the
        -- original finite grid.
        simpa [uNat, kNat, hi, Nat.min_eq_left hi_le, Nat.min_eq_left hi_succ_le] using
          hinc ⟨i, hi⟩
      · have hm_le : m ≤ i := Nat.le_of_not_gt hi
        have hconst :
            renewalProcess W (uNat (i + 1)) ω =
              renewalProcess W (uNat i) ω := by
          -- Proof comment: after the last finite grid point, the extension is constant, so every
          -- further increment vanishes.
          simp [uNat, Nat.min_eq_right hm_le,
            Nat.min_eq_right (le_trans hm_le (Nat.le_succ i))]
        simp [kNat, hi, hconst]
    have hendpointNat :
        ∀ j : ℕ, renewalProcess W (uNat j) ω = ∑ i ∈ Finset.range j, kNat i :=
      (nat_increment_event_iff_endpoint_counts hX0 hXmono).1 hincNat
    intro j
    -- Proof comment: on the original finite grid indices, the constant extension recovers the
    -- desired endpoint-count formula unchanged.
    have hmin : min j.1 m = j.1 := by
      omega
    simpa [uNat, kNat, hmin] using hendpointNat j.1
  · intro hcount
    intro i
    have hi_mono :
        renewalProcess W (u i.castSucc) ω ≤ renewalProcess W (u i.succ) ω :=
      renewalProcess_monotone W (hu (show i.castSucc ≤ i.succ by
        exact Nat.le_succ i.1)) ω
    have hi_prev :
        renewalProcess W (u i.castSucc) ω =
          ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 :=
      hcount i.castSucc
    have hi_next :
        renewalProcess W (u i.succ) ω =
          k i + ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 := by
      -- Proof comment: the next endpoint count adds exactly the current increment label `k i`.
      simpa [Finset.sum_range_succ, i.2, add_assoc, add_left_comm, add_comm] using
        hcount i.succ
    have hsum :
        renewalProcess W (u i.succ) ω =
          k i + renewalProcess W (u i.castSucc) ω := by
      calc
        renewalProcess W (u i.succ) ω
            = k i + ∑ j ∈ Finset.range i.1, if hj : j < m then k ⟨j, hj⟩ else 0 := hi_next
        _ = k i + renewalProcess W (u i.castSucc) ω := by
              rw [hi_prev]
    -- Proof comment: subtract the previous endpoint count from the next one.
    exact (Nat.sub_eq_iff_eq_add hi_mono).2 hsum

/-- On a zero-anchored finite grid, the increment prescription fixes the
count at the last grid point to the cumulative sum of the prescribed increments. -/
theorem renewalProcess_finGrid_last_count
    (W : ℕ → Ω → ℝ) {ω : Ω}
    {m : ℕ} {u : Fin (m + 1) → NNReal} (hu0 : u 0 = 0) (hu : Monotone u) (k : Fin m → ℕ)
    (hinc : ∀ i : Fin m,
      renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω = k i) :
    renewalProcess W (u (Fin.last m)) ω = ∑ i : Fin m, k i := by
  have hendpoint :=
    (renewalIncrementFinGrid_iff_endpointCounts_public W (ω := ω) hu0 hu k).1 hinc (Fin.last m)
  -- Proof comment: specialize the endpoint-count identity to the terminal grid point and rewrite
  -- the range sum as a `Fin`-indexed sum.
  calc
    renewalProcess W (u (Fin.last m)) ω
        = ∑ i ∈ Finset.range m, if hi : i < m then k ⟨i, hi⟩ else 0 := hendpoint
    _ = ∑ i : Fin m, k i := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hi]

/-- On a finite zero-anchored monotone grid, the count at the penultimate point is the sum
of the prescribed increments preceding that point. -/
theorem renewalProcess_finGrid_penultimate_count
    (W : ℕ → Ω → ℝ) {ω : Ω}
    {m : ℕ} {u : Fin (m + 2) → NNReal} (hu0 : u 0 = 0) (hu : Monotone u)
    (k : Fin (m + 1) → ℕ)
    (hinc : ∀ i : Fin (m + 1),
      renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω = k i) :
    renewalProcess W (u (Fin.castSucc (Fin.last m))) ω =
      ∑ i : Fin m, k i.castSucc := by
  let uPrefix : Fin (m + 1) → NNReal := fun j ↦ u j.castSucc
  have huPrefix0 : uPrefix 0 = 0 := by
    -- Proof comment: dropping the last grid point preserves the zero anchor.
    simpa [uPrefix] using hu0
  have huPrefix : Monotone uPrefix := by
    -- Proof comment: the prefix grid is the original grid precomposed with `Fin.castSucc`.
    intro a b hab
    exact hu (show a.castSucc ≤ b.castSucc by simpa using hab)
  have hprefix :
      ∀ i : Fin m,
        renewalProcess W (uPrefix i.succ) ω -
            renewalProcess W (uPrefix i.castSucc) ω =
          (fun i : Fin m ↦ k i.castSucc) i := by
    intro i
    -- Proof comment: the prefix increments are exactly the nonterminal coordinates of the snoc
    -- increment vector.
    simpa [uPrefix] using hinc i.castSucc
  -- Proof comment: apply the previous cumulative-count lemma to the prefix grid.
  simpa [uPrefix] using
    renewalProcess_finGrid_last_count
      W (ω := ω) (u := uPrefix) huPrefix0 huPrefix (fun i : Fin m ↦ k i.castSucc) hprefix

end ProbabilityTheory
