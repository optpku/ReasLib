/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import ReasLib.Probability.Distributions.Exponential
public import ReasLib.Probability.Process.Renewal
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import ReasLib.MeasureTheory.Integral.Countable
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explosion of a pure-birth process

A pure-birth path counts arrivals from a sequence of holding times and takes
value `⊤` when infinitely many levels have been reached. For exponential holding
times of rates `(n + 1)^2`, the mean time to reach level `n` is the sum of the
first `n` reciprocal squares. Since the series converges, the total holding
time is finite almost surely and the path reaches `⊤` at a finite time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

section

variable {Ω : Type u}

/-- At time `t`, the pure-birth path is the supremum of the levels `n + 1` whose arrival
time is at most `t`. If infinitely many levels have been reached, the path takes the cemetery
value `⊤`. -/
@[expose] def pureBirthPath (T : ℕ → Ω → ℝ) (t : NNReal) : Ω → WithTop ℕ :=
  fun ω ↦
    sSup {m | ∃ n : ℕ, m = (n + 1 : WithTop ℕ) ∧ arrivalTime T n ω ≤ (t : ℝ)}

/-- The total waiting time is the `ℝ≥0∞` sum of the interarrival times mapped by `ENNReal.ofReal`. -/
@[expose] def pureBirthTotalTime (T : ℕ → Ω → ℝ) : Ω → ℝ≥0∞ :=
  fun ω ↦ ∑' n : ℕ, ENNReal.ofReal (T n ω)

end

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable (P : Measure Ω) [IsProbabilityMeasure P]
variable (T : ℕ → Ω → ℝ)

omit [IsProbabilityMeasure P] in
/-- If the interarrival times have exponential laws of rates `(n + 1)^2`, the mean of the
`n`th waiting time is the reciprocal of its rate. -/
lemma integral_interarrival_sqRate
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) (n : ℕ) :
    P[T n] = 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hrate : 0 < ((n + 1 : ℝ) ^ 2) := by
    positivity
  -- Proof comment: move the expectation to the exponential reference law and use its mean
  -- formula.
  rw [(hT_law n).integral_eq]
  simpa only [Nat.cast_add, Nat.cast_one] using integral_id_expMeasure hrate

/-- Every finite arrival time is integrable when the interarrival times have exponential laws
of rates `(n + 1)^2`. -/
lemma integrable_arrivalTime_sqRate
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) :
    ∀ n : ℕ, Integrable (arrivalTime T n) P
  | 0 => by
      -- Proof comment: the zeroth arrival time is the constant zero function.
      rw [arrivalTime_zero]
      exact integrable_zero Ω ℝ P
  | n + 1 => by
      -- Proof comment: split the next arrival time into the previous partial sum and the next
      -- waiting time.
      simpa [arrivalTime_succ] using
        (integrable_arrivalTime_sqRate hT_law n).add
          (ProbabilityTheory.HasLaw.integrable_of_expMeasure (hT_law n))

/-- For exponential interarrivals of rates `(k + 1)^2`, the mean of the arrival time of
level `n + 1` is the sum of the first `n` reciprocal squares. -/
lemma integral_arrivalTime_sqRate
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) :
    ∀ n : ℕ, P[arrivalTime T n] =
      ∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) ^ 2)
  | 0 => by
      -- Proof comment: the zeroth arrival time is the empty partial sum.
      simp [arrivalTime]
  | n + 1 => by
      -- Proof comment: use the additive recursion for arrival times and insert the explicit mean
      -- of the `(n + 1)`st exponential waiting time.
      calc
        P[arrivalTime T (n + 1)]
          = P[arrivalTime T n] + P[T n] := by
              simpa [arrivalTime_succ] using
                integral_add
                  (integrable_arrivalTime_sqRate (P := P) (T := T) hT_law n)
                  (ProbabilityTheory.HasLaw.integrable_of_expMeasure (hT_law n))
        _ = (∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) + 1 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
              rw [integral_arrivalTime_sqRate hT_law n,
                integral_interarrival_sqRate P T hT_law n]
        _ = ∑ k ∈ Finset.range (n + 1), 1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
              simp [Finset.sum_range_succ]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- When all waiting times on a path are nonnegative, the `ℝ≥0∞` image of a finite arrival
time equals the corresponding partial sum of the total waiting time. -/
lemma ofReal_arrivalTime_eq_sum
    {ω : Ω} (hω_nonneg : ∀ n : ℕ, 0 ≤ T n ω) (n : ℕ) :
    ENNReal.ofReal (arrivalTime T n ω) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (T i ω) := by
  -- Proof comment: `arrivalTime` is already the finite partial sum, so `ofReal` distributes over
  -- the sum once the pathwise nonnegativity is available.
  simpa [arrivalTime] using
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.range n) (f := fun i ↦ T i ω)
      (fun i _ ↦ hω_nonneg i))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- On a path with nonnegative waiting times, the total waiting time is the supremum
of the finite arrival times mapped into `ℝ≥0∞`. -/
lemma pureBirthTotalTime_eq_iSup_arrivalTime
    {ω : Ω} (hω_nonneg : ∀ n : ℕ, 0 ≤ T n ω) :
    pureBirthTotalTime T ω = ⨆ n : ℕ, ENNReal.ofReal (arrivalTime T n ω) := by
  -- Proof comment: rewrite the infinite `ℝ≥0∞` series as the supremum of its finite partial
  -- sums, then identify each partial sum with the corresponding arrival time.
  rw [pureBirthTotalTime, ENNReal.tsum_eq_iSup_nat]
  congr with n
  exact (ofReal_arrivalTime_eq_sum (T := T) hω_nonneg n).symm

/-- The extended total waiting time is almost surely finite when the interarrival times
have exponential laws of rates `(n + 1)^2`. -/
lemma ae_pureBirthTotalTime_lt_top_sqRate
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) :
    ∀ᵐ ω ∂P, pureBirthTotalTime T ω < ∞ := by
  have hT_nonneg : ∀ n : ℕ, 0 ≤ᵐ[P] T n := fun n ↦ (hT_law n).ae_nonneg_of_expMeasure
  have hT_int : ∀ n : ℕ, Integrable (T n) P := fun n ↦ (hT_law n).integrable_of_expMeasure
  have h_meas : AEMeasurable (pureBirthTotalTime T) P :=
    AEMeasurable.tsum fun n ↦ (hT_law n).aemeasurable.ennreal_ofReal
  have h_lintegral :
      ∫⁻ ω, pureBirthTotalTime T ω ∂P =
        ∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
    calc
      ∫⁻ ω, pureBirthTotalTime T ω ∂P
          = ∑' n : ℕ, ENNReal.ofReal (P[T n]) :=
            MeasureTheory.lintegral_tsum_ofReal_eq_tsum_ofReal_integral hT_int hT_nonneg
      _ = ∑' n : ℕ, ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
            simp_rw [integral_interarrival_sqRate P T hT_law]
  have hsummable :
      Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))) := by
    refine ((Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)).congr ?_
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, abs_of_nonneg hn, Real.rpow_two]
  have h_ne_top :
      ∫⁻ ω, pureBirthTotalTime T ω ∂P ≠ ∞ := by
    rw [h_lintegral]
    exact hsummable.tsum_ofReal_lt_top.ne
  -- Proof comment: finite lower integral forces almost-sure finiteness of the `ℝ≥0∞`-valued
  -- total-time series.
  exact ae_lt_top' h_meas h_ne_top

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- If all arrival times are at most `t`, the pure-birth path is in the cemetery state
`⊤` at time `t`. -/
lemma pureBirthPath_eq_top_of_arrivalTime_le
    {t : NNReal} {ω : Ω}
    (harr : ∀ n : ℕ, arrivalTime T n ω ≤ (t : ℝ)) :
    pureBirthPath T t ω = ⊤ := by
  let S : Set (WithTop ℕ) :=
    {m | ∃ n : ℕ, m = (n + 1 : WithTop ℕ) ∧ arrivalTime T n ω ≤ (t : ℝ)}
  have hmem : ∀ n : ℕ, ((n + 1 : ℕ) : WithTop ℕ) ∈ S := by
    intro n
    exact ⟨n, rfl, harr n⟩
  -- Proof comment: every positive level belongs to the defining set, so the supremum cannot be a
  -- finite natural number.
  rw [pureBirthPath]
  refine WithTop.eq_top_iff_forall_ge.2 ?_
  intro N
  have hle_succ : ((N : ℕ) : WithTop ℕ) ≤ ((N + 1 : ℕ) : WithTop ℕ) :=
    WithTop.coe_le_coe.2 (Nat.le_succ N)
  exact le_trans hle_succ (le_sSup (hmem N))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
/-- When the waiting times on a path are nonnegative and their total is finite,
the pure-birth path is in the cemetery state `⊤` at the real value of the total waiting time. -/
lemma pureBirthPath_eq_top_of_totalTime_lt_top
    {ω : Ω}
    (hω_nonneg : ∀ n : ℕ, 0 ≤ T n ω)
    (hω_fin : pureBirthTotalTime T ω < ∞) :
    let t : NNReal := ⟨(pureBirthTotalTime T ω).toReal, ENNReal.toReal_nonneg⟩
    pureBirthPath T t ω = ⊤ := by
  dsimp
  refine pureBirthPath_eq_top_of_arrivalTime_le
      (T := T)
      (ω := ω)
      (t := ⟨(pureBirthTotalTime T ω).toReal, ENNReal.toReal_nonneg⟩) ?_
  intro n
  have hle_enn :
      ENNReal.ofReal (arrivalTime T n ω) ≤ pureBirthTotalTime T ω := by
    -- Proof comment: every finite arrival time is one term of the supremum describing the total
    -- waiting time.
    rw [pureBirthTotalTime_eq_iSup_arrivalTime (T := T) hω_nonneg]
    exact le_iSup (fun m : ℕ ↦ ENNReal.ofReal (arrivalTime T m ω)) n
  -- Proof comment: the finite `ℝ≥0∞` total time can be transported back to a real bound via
  -- `toReal`.
  exact (ENNReal.ofReal_le_iff_le_toReal hω_fin.ne).1 hle_enn

/-- When the interarrival times have exponential laws of rates `(n + 1)^2`, almost every
pure-birth path reaches the cemetery state at a finite time. -/
lemma ae_pureBirthPath_eq_top_sqRate
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) :
    ∀ᵐ ω ∂P, ∃ t : NNReal, pureBirthPath T t ω = ⊤ := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ᵐ[P] T n := fun n ↦ ProbabilityTheory.HasLaw.ae_nonneg_of_expMeasure (hT_law n)
  have h_all_nonneg : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ T n ω := ae_all_iff.2 h_nonneg
  -- Proof comment: on the full-measure event where every waiting time is nonnegative and the
  -- total time is finite, the total time itself supplies the exploding horizon.
  filter_upwards
      [h_all_nonneg, ae_pureBirthTotalTime_lt_top_sqRate (P := P) (T := T) hT_law]
      with ω hω_nonneg hω_fin
  refine ⟨⟨(pureBirthTotalTime T ω).toReal, ENNReal.toReal_nonneg⟩, ?_⟩
  exact pureBirthPath_eq_top_of_totalTime_lt_top
    (T := T) (ω := ω) hω_nonneg hω_fin

-- Proof sketch: each level time is a finite sum of waiting times, so its expectation is the sum
-- of the exponential means `1 / (k + 1)^2`; the total waiting-time series is almost surely
-- finite, and its `toReal` therefore bounds every arrival time and forces explosion.
/-- If the interarrival times have exponential laws of rates `(n + 1)^2`, the arrival time
of level `n + 1` has mean `∑_{k=1}^n 1 / k^2`, and the pure-birth path almost surely
reaches the cemetery state at a finite time. -/
theorem pureBirth_sqRate_mean_and_explosion
    (hT_law : ∀ n : ℕ, HasLaw (T n) (expMeasure ((n + 1 : ℝ) ^ 2)) P) :
    (∀ n : ℕ, P[arrivalTime T n] =
      ∑ k ∈ Finset.range n, 1 / (((k + 1 : ℕ) : ℝ) ^ 2)) ∧
    ∀ᵐ ω ∂P, ∃ t : NNReal, pureBirthPath T t ω = ⊤ := by
  -- Proof comment: the first component is the arrival-time expectation recursion, and the second
  -- component is the almost-sure explosion obtained from the finite total waiting time.
  exact ⟨integral_arrivalTime_sqRate (P := P) (T := T) hT_law,
    ae_pureBirthPath_eq_top_sqRate (P := P) (T := T) hT_law⟩

end

end ProbabilityTheory
