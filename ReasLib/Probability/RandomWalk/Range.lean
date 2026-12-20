/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Notation
public import ReasLib.Dynamics.BirkhoffSum.Convergence
public import ReasLib.MeasureTheory.Function.ConditionalExpectation.DominatedConvergence
public import ReasLib.Probability.Process.Stationary
public import ReasLib.Probability.RandomWalk.Path

import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import ReasLib.Dynamics.BirkhoffSum.Indicator

/-!
# Asymptotic range of a random walk with stationary increments

Under a stationary law for the increments, the number of distinct positions visited
through time `n`, divided by `n`, converges almost surely to the conditional
probability of never returning to the origin given the shift-invariant `σ`-algebra.
The proof counts last visits using finite and infinite no-return events on shifted
paths. For integer paths, a separate bound shows that the normalized range tends
to zero whenever the partial sums divided by time tend to zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory
open scoped MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory.RandomWalk

universe u

variable {E : Type u} [AddCancelCommMonoid E]

/-- The finite-horizon indicators converge pointwise to the indicator of
`neverReturnsToOrigin`. -/
private lemma indicator_avoidsOriginPrefix_tendsto (ω : ℕ → E) :
    Tendsto
      (fun m : ℕ ↦ Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ)) ω)
      atTop
      (nhds (Set.indicator neverReturnsToOrigin (fun _ ↦ (1 : ℝ)) ω)) := by
  by_cases hω : ω ∈ neverReturnsToOrigin
  · -- Proof comment: if the walk never returns, then every finite-horizon indicator is already
    -- constantly `1`.
    have hPrefix : ∀ m : ℕ, ω ∈ avoidsOriginPrefix (E := E) m := by
      intro m
      rw [mem_avoidsOriginPrefix_iff]
      intro n hn _
      exact (mem_neverReturnsToOrigin_iff ω).mp hω n hn
    refine tendsto_const_nhds.congr' ?_
    exact Filter.Eventually.of_forall fun m ↦ by simp [hω, hPrefix m]
  · -- Proof comment: once a concrete return time is found, all larger finite-horizon indicators
    -- are constantly `0`.
    rw [mem_neverReturnsToOrigin_iff] at hω
    push Not at hω
    rcases hω with ⟨n, hn, hZero⟩
    have hNever : ω ∉ neverReturnsToOrigin := by
      rw [mem_neverReturnsToOrigin_iff]
      intro hMem
      exact hMem n hn hZero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have hNotMem : ω ∉ avoidsOriginPrefix (E := E) m := by
      rw [mem_avoidsOriginPrefix_iff]
      intro hMem
      exact hMem n hn hm hZero
    simp [hNotMem, hNever]

section Measurability

variable [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]

/-- Conditional probabilities of the finite-horizon no-return events
converge almost surely to the conditional probability of `neverReturnsToOrigin`. -/
private lemma ae_tendsto_condExp_indicator_avoidsOriginPrefix
    (P : Measure (ℕ → E)) [IsProbabilityMeasure P] :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun m : ℕ ↦
          (P[Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.invariants (fun (ω : ℕ → E) (j : ℕ) ↦ Stream'.tail ω j)]) ω)
        atTop
        (nhds ((P[Set.indicator neverReturnsToOrigin (fun _ ↦ (1 : ℝ)) |
            MeasurableSpace.invariants (fun (ω : ℕ → E) (j : ℕ) ↦ Stream'.tail ω j)]) ω)) := by
  -- Proof comment: dominated convergence applies to the decreasing indicator family because every
  -- term is bounded by the integrable constant `1`.
  have hMeas :
      ∀ m : ℕ,
        AEStronglyMeasurable
          (Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ))) P := by
    intro m
    exact
      (measurable_const.indicator
        (measurableSet_avoidsOriginPrefix (E := E) m)).aestronglyMeasurable
  have hDom : Integrable (fun _ : ℕ → E ↦ (1 : ℝ)) P := integrable_const 1
  have hBound :
      ∀ m : ℕ, ∀ᵐ ω ∂P,
        |Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
    intro m
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ avoidsOriginPrefix (E := E) m
      · simp [Set.indicator_of_mem, hω]
      · simp [Set.indicator_of_notMem, hω]
  have hPointwise :
      ∀ᵐ ω ∂P,
        Tendsto
          (fun m : ℕ ↦
            Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ)) ω)
          atTop
          (nhds (Set.indicator neverReturnsToOrigin (fun _ ↦ (1 : ℝ)) ω)) :=
    Filter.Eventually.of_forall
      (indicator_avoidsOriginPrefix_tendsto (E := E))
  exact
    tendsto_ae_condExp_of_dominated_convergence
      (P := P) (MeasurableSpace.invariants_le (fun (ω : ℕ → E) (j : ℕ) ↦ Stream'.tail ω j))
      hMeas hDom hBound hPointwise

end Measurability

/-- The lower deterministic range-count bound becomes a lower bound by
the Birkhoff average of the no-return indicator. -/
private lemma average_neverReturns_le_rangeCount_div (ω : ℕ → E) (n : ℕ) :
    birkhoffAverage ℝ (fun (ξ : ℕ → E) (j : ℕ) ↦ Stream'.tail ξ j)
        (Set.indicator neverReturnsToOrigin (fun _ ↦ (1 : ℝ))) n ω ≤
      (rangeCount ω n : ℝ) / n := by
  -- Proof comment: rewrite the average as a counting ratio, then divide the deterministic
  -- counting inequality by `n`.
  rw [birkhoffAverage_indicator_eq_ncard_div]
  have hcount :
      ({k : ℕ | k < n ∧ (Stream'.tail^[k]) ω ∈ neverReturnsToOrigin}.ncard : ℝ) ≤
        rangeCount ω n := by
    exact_mod_cast ncard_neverReturnsTimes_le_rangeCount (E := E) ω n
  exact div_le_div_of_nonneg_right hcount (by positivity)

/-- The upper deterministic range-count bound becomes an upper bound by
the Birkhoff average of the finite-horizon no-return indicator plus the suffix error term. -/
private lemma rangeCount_div_le_suffix_add_average_prefix
    (ω : ℕ → E) {m n : ℕ} (hmn : m ≤ n) :
    (rangeCount ω n : ℝ) / n ≤
      ((m + 1 : ℝ) / n) +
        birkhoffAverage ℝ (fun (ξ : ℕ → E) (j : ℕ) ↦ Stream'.tail ξ j)
          (Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ))) n ω := by
  -- Proof comment: cast the deterministic upper counting inequality to `ℝ`, divide by `n`, and
  -- rewrite the second counting ratio as a Birkhoff average.
  have hcount :
      (rangeCount ω n : ℝ) ≤
        (m + 1 : ℝ) +
          ({k : ℕ | k < n ∧
              (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard : ℝ) := by
    exact_mod_cast rangeCount_le_suffix_add_ncard_avoidsOriginPrefix (E := E) ω hmn
  have hdiv :
      (rangeCount ω n : ℝ) / n ≤
        ((m + 1 : ℝ) +
            ({k : ℕ | k < n ∧
                (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard : ℝ)) / n :=
    div_le_div_of_nonneg_right hcount (by positivity)
  rw [birkhoffAverage_indicator_eq_ncard_div]
  calc
    (rangeCount ω n : ℝ) / n ≤
        ((m + 1 : ℝ) +
            ({k : ℕ | k < n ∧
                (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard : ℝ)) / n :=
      hdiv
    _ =
        ((m + 1 : ℝ) / n) +
          (({k : ℕ | k < n ∧
              (Stream'.tail^[k]) ω ∈ avoidsOriginPrefix (E := E) m}.ncard : ℝ) / n) := by
      ring

variable [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSingletonClass E]

-- Stationarity of the coordinate process gives shift-invariance of the path law.
-- In a cancellative additive state space, the event
-- `neverReturnsToOrigin` on the shifted increment path is exactly the event that the original
-- walk never revisits its current position after the shift time. Apply Birkhoff's ergodic theorem
-- to the indicators of this event and its finite-horizon approximations. The lower and upper
-- bounds on `R_n / n` coming from last-visit indicators then squeeze the limit to the conditional
-- probability `P⟦A | 𝒯⟧` of the no-return event `A` given the invariant `σ`-algebra
-- `𝒯 = MeasurableSpace.invariants Stream'.tail` of the shift.
/-- For a stationary probability law on one-sided paths in a cancellative commutative additive
monoid with measurable addition and measurable singletons, the range count divided by time
converges almost surely to the conditional probability of never returning to the origin,
given the invariant σ-algebra of the left shift. Cancellativity identifies no return of the
shifted path with no later revisit to the original walk's position at the shift time. -/
theorem tendsto_rangeCount_div_ae_condProb_invariants
    (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (hstationary : IsStationaryProcess Function.eval P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (rangeCount ω n : ℝ) / n) atTop
        (nhds ((P⟦neverReturnsToOrigin |
          MeasurableSpace.invariants (fun (ω : ℕ → E) (j : ℕ) ↦ Stream'.tail ω j)⟧) ω)) := by
  let shift : (ℕ → E) → ℕ → E := fun ω j ↦ Stream'.tail ω j
  let g : (ℕ → E) → ℝ := Set.indicator neverReturnsToOrigin (fun _ ↦ (1 : ℝ))
  let gm : ℕ → (ℕ → E) → ℝ :=
    fun m ↦ Set.indicator (avoidsOriginPrefix (E := E) m) (fun _ ↦ (1 : ℝ))
  have hτ : MeasurePreserving shift P P :=
    (canonical_process_stationary_iff_measurePreserving_tail (E := E) P).mp hstationary
  have hgInt : Integrable g P := by
    -- Proof comment: the indicator of a measurable event is integrable because it is bounded by
    -- the integrable constant `1`.
    simpa [g] using
      (integrable_const (1 : ℝ)).indicator measurableSet_neverReturnsToOrigin
  have hgmInt : ∀ m : ℕ, Integrable (gm m) P := by
    intro m
    -- Proof comment: the same bounded-indicator argument applies to every finite-horizon event.
    simpa [gm] using
      (integrable_const (1 : ℝ)).indicator
        (measurableSet_avoidsOriginPrefix (E := E) m)
  have hBirkhoffA :
      ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ shift g n ω) atTop
          (nhds ((P[g | MeasurableSpace.invariants shift]) ω)) :=
    birkhoffAverage_tendsto_ae_condExp_invariants (P := P) (τ := shift) hτ hgInt
  have hBirkhoffAm :
      ∀ m : ℕ,
        ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ shift (gm m) n ω) atTop
            (nhds ((P[gm m | MeasurableSpace.invariants shift]) ω)) := by
    intro m
    exact
      birkhoffAverage_tendsto_ae_condExp_invariants (P := P) (τ := shift) hτ (hgmInt m)
  have hCond :
      ∀ᵐ ω ∂P,
        Tendsto (fun m : ℕ ↦ (P[gm m | MeasurableSpace.invariants shift]) ω) atTop (nhds ((P[g | MeasurableSpace.invariants shift]) ω)) := by
    simpa [g, gm] using
      ae_tendsto_condExp_indicator_avoidsOriginPrefix (E := E) (P := P)
  have hBirkhoffAmAll :
      ∀ᵐ ω ∂P,
        ∀ m : ℕ,
          Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ shift (gm m) n ω) atTop
            (nhds ((P[gm m | MeasurableSpace.invariants shift]) ω)) := by
    exact ae_all_iff.2 hBirkhoffAm
  filter_upwards [hBirkhoffA, hBirkhoffAmAll, hCond] with ω hωA hωAm hωCond
  let c : ℝ := (P[g | MeasurableSpace.invariants shift]) ω
  have hωA' : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ shift g n ω) atTop (nhds c) :=
    hωA
  have hωCond' : Tendsto (fun m : ℕ ↦ (P[gm m | MeasurableSpace.invariants shift]) ω) atTop (nhds c) :=
    hωCond
  -- Proof comment: after fixing `ω` in the full-measure set where all needed convergence facts
  -- hold, choose a finite horizon `m` and squeeze the range-count ratio between the lower and
  -- upper Birkhoff averages with a vanishing prefix error.
  rw [NormedAddCommGroup.tendsto_atTop]
  intro ε εpos
  obtain ⟨δ, hδpos, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ + δ + δ < ε := by
    refine ⟨ε / 4, by positivity, ?_⟩
    linarith
  obtain ⟨m, hmCond⟩ := (NormedAddCommGroup.tendsto_atTop.mp hωCond') δ hδpos
  have hδltε : δ < ε := by
    linarith
  have hmCondClose : ‖(P[gm m | MeasurableSpace.invariants shift]) ω - c‖ < δ := hmCond m le_rfl
  have hmCondUpper : (P[gm m | MeasurableSpace.invariants shift]) ω < c + δ := by
    have hAbs : |(P[gm m | MeasurableSpace.invariants shift]) ω - c| < δ := by
      simpa [Real.norm_eq_abs] using hmCondClose
    have hBounds := abs_lt.mp hAbs
    linarith
  obtain ⟨NA, hNA⟩ := (NormedAddCommGroup.tendsto_atTop.mp hωA') δ hδpos
  obtain ⟨NAm, hNAm⟩ := (NormedAddCommGroup.tendsto_atTop.mp (hωAm m)) δ hδpos
  have hPrefix :
      Tendsto (fun n : ℕ ↦ ((m + 1 : ℝ) / n)) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ ↦ (m + 1 : ℝ)) atTop (nhds (m + 1 : ℝ)) :=
      tendsto_const_nhds
    simpa [div_eq_mul_inv, one_div, mul_comm, mul_left_comm, mul_assoc] using
      hconst.mul tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨NPrefix, hPrefixNear⟩ := (NormedAddCommGroup.tendsto_atTop.mp hPrefix) δ hδpos
  refine ⟨max (max NA NAm) (max NPrefix m), ?_⟩
  intro n hn
  have hNAle : NA ≤ n := by
    exact
      le_trans
        (le_max_left NA NAm)
        (le_trans (le_max_left (max NA NAm) (max NPrefix m)) hn)
  have hNAmle : NAm ≤ n := by
    exact
      le_trans
        (le_max_right NA NAm)
        (le_trans (le_max_left (max NA NAm) (max NPrefix m)) hn)
  have hNPrefixle : NPrefix ≤ n := by
    exact
      le_trans
        (le_max_left NPrefix m)
        (le_trans (le_max_right (max NA NAm) (max NPrefix m)) hn)
  have hmle : m ≤ n := by
    exact
      le_trans
        (le_max_right NPrefix m)
        (le_trans (le_max_right (max NA NAm) (max NPrefix m)) hn)
  let a : ℝ := (rangeCount ω n : ℝ) / n
  have hLowerClose : ‖birkhoffAverage ℝ shift g n ω - c‖ < δ := hNA n hNAle
  have hLowerBase : c - δ < birkhoffAverage ℝ shift g n ω := by
    have hAbs : |birkhoffAverage ℝ shift g n ω - c| < δ := by
      simpa [Real.norm_eq_abs] using hLowerClose
    have hBounds := abs_lt.mp hAbs
    linarith
  have hLowerDet : birkhoffAverage ℝ shift g n ω ≤ a :=
    average_neverReturns_le_rangeCount_div ω n
  have hUpperClose :
      ‖birkhoffAverage ℝ shift (gm m) n ω - (P[gm m | MeasurableSpace.invariants shift]) ω‖ < δ := hNAm n hNAmle
  have hUpperBirkhoff :
      birkhoffAverage ℝ shift (gm m) n ω < (P[gm m | MeasurableSpace.invariants shift]) ω + δ := by
    have hAbs : |birkhoffAverage ℝ shift (gm m) n ω - (P[gm m | MeasurableSpace.invariants shift]) ω| < δ := by
      simpa [Real.norm_eq_abs] using hUpperClose
    have hBounds := abs_lt.mp hAbs
    linarith
  have hPrefixClose : ‖((m + 1 : ℝ) / n) - 0‖ < δ := hPrefixNear n hNPrefixle
  have hPrefixLt : ((m + 1 : ℝ) / n) < δ := by
    have hAbs : |(m + 1 : ℝ)| / |(n : ℝ)| < δ := by
      simpa [Real.norm_eq_abs] using hPrefixClose
    simpa [abs_of_nonneg (show 0 ≤ (m + 1 : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n : ℝ) by positivity)] using hAbs
  have hUpperDet :
      a ≤ ((m + 1 : ℝ) / n) + birkhoffAverage ℝ shift (gm m) n ω :=
    rangeCount_div_le_suffix_add_average_prefix ω hmle
  have hLower : c - ε < a := by
    linarith [hLowerBase, hLowerDet, hδltε]
  have hUpper : a < c + ε := by
    linarith [hUpperDet, hPrefixLt, hUpperBirkhoff, hmCondUpper, hδε]
  have hLeft : -ε < a - c := by
    linarith
  have hRight : a - c < ε := by
    linarith
  have hAbs : |a - c| < ε := by
    rw [abs_lt]
    exact ⟨hLeft, hRight⟩
  simpa [a, Real.norm_eq_abs] using hAbs

/-- The maximum absolute value of the integer partial sums at times `0` through `n`. -/
private noncomputable def prefixMaxNatAbs (ω : ℕ → ℤ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _))
    (fun k ↦ Int.natAbs (pathPartialSum ω k))

/-- Each partial sum through time `n` lies in the symmetric integer interval whose radius is
the maximum absolute partial sum through time `n`. -/
private lemma pathPartialSum_mem_Icc_prefixMaxNatAbs (ω : ℕ → ℤ) {k n : ℕ} (hkn : k ≤ n) :
    pathPartialSum ω k ∈
      Set.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ) := by
  -- The defining supremum controls the absolute value of each earlier partial
  -- sum, and the absolute-value bound is equivalent to membership in the symmetric interval.
  have hk_mem : k ∈ Finset.range (n + 1) := by
    exact Finset.mem_range.2 (Nat.lt_succ_of_le hkn)
  have hk_le :
      Int.natAbs (pathPartialSum ω k) ≤ prefixMaxNatAbs ω n := by
    unfold prefixMaxNatAbs
    exact Finset.le_sup' (fun j ↦ Int.natAbs (pathPartialSum ω j)) hk_mem
  have hk_le' :
      ((Int.natAbs (pathPartialSum ω k) : ℕ) : ℤ) ≤
        (prefixMaxNatAbs ω n : ℤ) := by
    exact_mod_cast hk_le
  have hk_abs :
      |pathPartialSum ω k| ≤ (prefixMaxNatAbs ω n : ℤ) := by
    simpa [Int.natCast_natAbs] using hk_le'
  simpa [Set.mem_Icc] using abs_le.mp hk_abs

/-- The range count through time `n` is bounded by the cardinality of the symmetric interval
determined by the maximum absolute partial sum through time `n`. -/
private lemma rangeCount_le_twicePrefixMaxNatAbs_add_one (ω : ℕ → ℤ) (n : ℕ) :
    rangeCount ω n ≤ 2 * prefixMaxNatAbs ω n + 1 := by
  let visited : Set ℤ := Set.range fun k : Fin (n + 1) ↦ pathPartialSum ω k
  have hsubset :
      visited ⊆ Set.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ) := by
    intro x hx
    rcases hx with ⟨k, rfl⟩
    exact
      pathPartialSum_mem_Icc_prefixMaxNatAbs ω (Nat.lt_succ_iff.mp k.2)
  have hcard :
      visited.ncard ≤
        (Set.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ)).ncard := by
    -- The visited-value set is a subset of one concrete finite interval.
    exact Set.ncard_le_ncard hsubset (Set.finite_Icc _ _)
  have hinterval :
      (Set.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ)).ncard =
        2 * prefixMaxNatAbs ω n + 1 := by
    -- The symmetric interval `[-M, M]` contains exactly `2 * M + 1` integers.
    have hintervalNat :
        (Finset.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ)).card =
          2 * prefixMaxNatAbs ω n + 1 := by
      rw [Int.card_Icc]
      omega
    simpa [Set.ncard_eq_toFinset_card', Set.toFinset_Icc] using hintervalNat
  calc
    rangeCount ω n = visited.ncard := rfl
    _ ≤ (Set.Icc (-(prefixMaxNatAbs ω n : ℤ)) (prefixMaxNatAbs ω n : ℤ)).ncard := hcard
    _ = 2 * prefixMaxNatAbs ω n + 1 := hinterval

/-- If the integer partial sums divided by time tend to zero, their running maximum in absolute
value divided by time also tends to zero. -/
private lemma tendsto_prefixMaxNatAbs_div_of_partialSum (ω : ℕ → ℤ)
    (hpartial :
      Tendsto (fun n : ℕ ↦ ((pathPartialSum ω n : ℤ) : ℝ) / n) atTop
        (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (prefixMaxNatAbs ω n : ℝ) / n) atTop (nhds 0) := by
  -- Fix `ε > 0`, split the index attaining the prefix maximum into a finite
  -- prefix part and a tail part, and control the two pieces separately.
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  rcases Metric.tendsto_atTop.1 hpartial (ε / 2) (half_pos hε) with ⟨N0, hN0⟩
  let m : ℕ := max 1 N0
  let C : ℕ := prefixMaxNatAbs ω m
  have hCzero : Tendsto (fun n : ℕ ↦ (C : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rcases Metric.tendsto_atTop.1 hCzero (ε / 2) (half_pos hε) with ⟨N1, hN1⟩
  refine ⟨max m N1, ?_⟩
  intro n hn
  have hm_le_n : m ≤ n := le_trans (le_max_left _ _) hn
  have hN1_le_n : N1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos_nat : 0 < n := by
    have h1_le_n : 1 ≤ n := le_trans (le_max_left 1 N0) hm_le_n
    exact Nat.succ_le_iff.mp h1_le_n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  obtain ⟨k, hk_mem, hk_max⟩ :=
    (Finset.range (n + 1)).exists_mem_eq_sup' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero _))
      (fun j ↦ Int.natAbs (pathPartialSum ω j))
  have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.1 hk_mem)
  have hk_max' : prefixMaxNatAbs ω n = Int.natAbs (pathPartialSum ω k) := by
    simpa [prefixMaxNatAbs] using hk_max
  have hk_max_real :
      (prefixMaxNatAbs ω n : ℝ) = |((pathPartialSum ω k : ℤ) : ℝ)| := by
    calc
      (prefixMaxNatAbs ω n : ℝ) =
          (((Int.natAbs (pathPartialSum ω k) : ℕ) : ℤ) : ℝ) := by
            exact_mod_cast hk_max'
      _ = |((pathPartialSum ω k : ℤ) : ℝ)| := by
            rw [Int.natCast_natAbs, Int.cast_abs]
  have hhalf_lt : ε / 2 < ε := by linarith
  by_cases hkm : k ≤ m
  · have hk_le_C :
        Int.natAbs (pathPartialSum ω k) ≤ C := by
      change Int.natAbs (pathPartialSum ω k) ≤ prefixMaxNatAbs ω m
      unfold prefixMaxNatAbs
      exact Finset.le_sup' (fun j ↦ Int.natAbs (pathPartialSum ω j))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hkm))
    have hk_le_C_real : (prefixMaxNatAbs ω n : ℝ) ≤ (C : ℝ) := by
      rw [hk_max']
      exact_mod_cast hk_le_C
    have hCsmall : (C : ℝ) / n < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (C : ℝ) / n)] using hN1 n hN1_le_n
    have hratio :
        dist ((prefixMaxNatAbs ω n : ℝ) / n) 0 < ε / 2 := by
      have hratio' :
          (prefixMaxNatAbs ω n : ℝ) / n < ε / 2 := by
        exact lt_of_le_of_lt
          (div_le_div_of_nonneg_right hk_le_C_real (by positivity))
          hCsmall
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (prefixMaxNatAbs ω n : ℝ) / n)] using
        hratio'
    exact lt_trans hratio hhalf_lt
  · have hm_lt_k : m < k := lt_of_not_ge hkm
    have hN0_le_k : N0 ≤ k := le_trans (le_max_right 1 N0) (Nat.le_of_lt hm_lt_k)
    have hk_pos : (0 : ℝ) < k := by
      have hk_pos_nat : 0 < k := by omega
      exact_mod_cast hk_pos_nat
    have hk_small :
        |((pathPartialSum ω k : ℤ) : ℝ)| / k < ε / 2 := by
      simpa [Real.dist_eq, abs_div, abs_of_nonneg hk_pos.le] using hN0 k hN0_le_k
    have hk_small' :
        |((pathPartialSum ω k : ℤ) : ℝ)| < (ε / 2) * k := by
      exact (div_lt_iff₀ hk_pos).mp hk_small
    have hk_lt :
        (prefixMaxNatAbs ω n : ℝ) < (ε / 2) * n := by
      calc
        (prefixMaxNatAbs ω n : ℝ) =
            |((pathPartialSum ω k : ℤ) : ℝ)| := hk_max_real
        _ < (ε / 2) * k := hk_small'
        _ ≤ (ε / 2) * n := by
          gcongr
    have hratio :
        dist ((prefixMaxNatAbs ω n : ℝ) / n) 0 < ε / 2 := by
      have hratio' :
          (prefixMaxNatAbs ω n : ℝ) / n < ε / 2 := by
        exact (div_lt_iff₀ hn_pos).2 hk_lt
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (prefixMaxNatAbs ω n : ℝ) / n)] using
        hratio'
    exact lt_trans hratio hhalf_lt

/-- For an integer increment path, if the partial sums divided by time tend to zero, then
the range count divided by time also tends to zero. -/
lemma tendsto_rangeCount_div_of_partialSum (ω : ℕ → ℤ)
    (hpartial :
      Tendsto (fun n : ℕ ↦ ((pathPartialSum ω n : ℤ) : ℝ) / n) atTop
        (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (rangeCount ω n : ℝ) / n) atTop (nhds 0) := by
  -- Squeeze the range-count ratio between `0` and the interval-count bound coming
  -- from the prefix maximum, then invoke the prefix-maximum asymptotic lemma.
  have hprefix :
      Tendsto (fun n : ℕ ↦ (prefixMaxNatAbs ω n : ℝ) / n) atTop (nhds 0) :=
    tendsto_prefixMaxNatAbs_div_of_partialSum ω hpartial
  have hone :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hupper :
      Tendsto
        (fun n : ℕ ↦ 2 * ((prefixMaxNatAbs ω n : ℝ) / n) + (1 : ℝ) / n)
        atTop
        (nhds 0) := by
    simpa using (hprefix.const_mul 2).add hone
  refine squeeze_zero (fun n ↦ by positivity) ?_ hupper
  intro n
  have hcount :
      (rangeCount ω n : ℝ) ≤ 2 * (prefixMaxNatAbs ω n : ℝ) + 1 := by
    exact_mod_cast rangeCount_le_twicePrefixMaxNatAbs_add_one ω n
  calc
    (rangeCount ω n : ℝ) / n ≤
        (2 * (prefixMaxNatAbs ω n : ℝ) + 1) / n := by
      exact div_le_div_of_nonneg_right hcount (by positivity)
    _ = 2 * ((prefixMaxNatAbs ω n : ℝ) / n) + (1 : ℝ) / n := by
      ring

end ProbabilityTheory.RandomWalk
