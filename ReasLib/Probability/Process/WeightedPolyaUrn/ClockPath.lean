/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.WeightedPolyaUrn
public import ReasLib.Probability.Process.Renewal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Clock paths for a weighted Pólya urn

Two sequences of waiting times give one cumulative arrival clock per color.
The draw sequence merges the two lists by taking the earlier next arrival,
with ties assigned to red. For strictly positive waits, the draw sequence
eventually uses only one color exactly when the two total clock times differ.
The color with the smaller total time is then drawn forever after a finite prefix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.WeightedPolyaUrn

/-- A trajectory of nonnegative waiting times for two colors. The values `ω (true, n)`
and `ω (false, n)` are the `(n + 1)`st black and red waiting times. -/
abbrev ClockTrajectory := Bool × ℕ → NNReal

/-- The arrival time of one color after its first `n` waiting times, including time zero for
`n = 0`. -/
@[expose] def colorArrivalTime (color : Bool) (n : ℕ) : ClockTrajectory → ℝ :=
  arrivalTime (fun k ω ↦ (ω (color, k) : ℝ)) n

/-- The black/red draw counts after the first `n` draws of the clock-embedded urn process. -/
@[expose] def drawCounts : ℕ → ClockTrajectory → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, ω =>
      let counts := drawCounts n ω
      if colorArrivalTime true (counts.1 + 1) ω <
          colorArrivalTime false (counts.2 + 1) ω then
        (counts.1 + 1, counts.2)
      else
        (counts.1, counts.2 + 1)

/-- The draw process merges the two sequences of clock arrivals. Black is `true` and red is
`false`. Ties go to red. -/
@[expose] def drawProcess (n : ℕ) (ω : ClockTrajectory) : Bool :=
  let counts := drawCounts n ω
  colorArrivalTime true (counts.1 + 1) ω <
    colorArrivalTime false (counts.2 + 1) ω

/-- The Boolean draw process is `true` exactly when the next black
arrival beats the next red arrival at the current deterministic draw counts. -/
lemma drawProcess_true_iff
    (n : ℕ) (ω : ClockTrajectory) :
    drawProcess n ω = true ↔
      colorArrivalTime true ((drawCounts n ω).1 + 1) ω <
        colorArrivalTime false ((drawCounts n ω).2 + 1) ω := by
  -- Proof comment: `drawProcess` is defined by exactly this next-arrival comparison.
  simp [drawProcess]

/-- The Boolean draw process is `false` exactly when the next red
arrival is no later than the next black arrival at the current draw counts. -/
lemma drawProcess_false_iff
    (n : ℕ) (ω : ClockTrajectory) :
    drawProcess n ω = false ↔
      colorArrivalTime false ((drawCounts n ω).2 + 1) ω ≤
        colorArrivalTime true ((drawCounts n ω).1 + 1) ω := by
  -- Proof comment: the `false` branch is the complementary weak inequality to the `true` race.
  simp [drawProcess, not_lt]

/-- The total clock time of one fixed color, written as the infinite sum of its successive
nonnegative waiting times. -/
@[expose] def colorTotalTime (color : Bool) (ω : ClockTrajectory) : ℝ≥0∞ :=
  ∑' n : ℕ, (ω (color, n) : ℝ≥0∞)

/-- The finite arrival time of one color is exactly the corresponding
finite partial sum of that color's clock increments, viewed in `ℝ≥0∞`. -/
lemma ofReal_colorArrivalTime
    (color : Bool) (n : ℕ) (ω : ClockTrajectory) :
    ENNReal.ofReal (colorArrivalTime color n ω) =
      ∑ i ∈ Finset.range n, (ω (color, i) : ℝ≥0∞) := by
  -- Proof comment: each increment already lives in `NNReal`, so `ofReal` turns the real-valued
  -- arrival-time sum back into the corresponding `ℝ≥0∞` partial sum.
  simp [colorArrivalTime, arrivalTime, ENNReal.ofReal_sum_of_nonneg]

/-- The total clock time of one color is the supremum of its finite
arrival times. -/
lemma colorTotalTime_eq_iSup_arrivalTime
    (color : Bool) (ω : ClockTrajectory) :
    colorTotalTime color ω =
      ⨆ n : ℕ, ENNReal.ofReal (colorArrivalTime color n ω) := by
  -- Proof comment: `ENNReal.tsum_eq_iSup_nat` rewrites the infinite sum as the supremum of its
  -- finite partial sums, and the previous lemma identifies those partial sums with arrival times.
  rw [colorTotalTime, ENNReal.tsum_eq_iSup_nat]
  congr with n
  exact (ofReal_colorArrivalTime color n ω).symm

/-- If all increments of one color are strictly positive, then the
arrival times of that color form a strictly increasing sequence. -/
lemma colorArrivalTime_strictMono_of_pos
    (color : Bool) (ω : ClockTrajectory)
    (hpos : ∀ n : ℕ, 0 < ω (color, n)) :
    StrictMono (fun n : ℕ ↦ colorArrivalTime color n ω) := by
  -- Proof comment: each successor step adds the next strictly positive interarrival time.
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hstep : 0 < ((ω (color, n) : NNReal) : ℝ) := by
    exact_mod_cast hpos n
  simpa [colorArrivalTime, arrivalTime_succ] using
    (lt_add_of_pos_right (colorArrivalTime color n ω) hstep)

/-- If all increments of one color are strictly positive, then every
finite arrival time stays strictly below that color's total clock time. -/
lemma colorArrivalTime_lt_totalTime_of_pos
    (color : Bool) (ω : ClockTrajectory)
    (hpos : ∀ n : ℕ, 0 < ω (color, n)) (n : ℕ) :
    ENNReal.ofReal (colorArrivalTime color n ω) <
      colorTotalTime color ω := by
  -- Proof comment: the `(n + 1)`st partial sum is strictly larger than the `n`th one because the
  -- next increment is positive, and the total time dominates every finite partial sum.
  rw [colorTotalTime_eq_iSup_arrivalTime]
  refine lt_of_lt_of_le ?_
    (le_iSup
      (fun m : ℕ ↦ ENNReal.ofReal (colorArrivalTime color m ω))
      (n + 1))
  rw [ofReal_colorArrivalTime, ofReal_colorArrivalTime]
  rw [Finset.sum_range_succ]
  have hstep : (0 : ℝ≥0∞) < (ω (color, n) : ℝ≥0∞) := by
    exact_mod_cast hpos n
  have hsum_ne_top :
      (∑ i ∈ Finset.range n, (ω (color, i) : ℝ≥0∞)) ≠ ∞ := by
    simp
  simpa [add_comm, add_left_comm, add_assoc] using ENNReal.lt_add_right hsum_ne_top hstep.ne'

/-- After `n` draws, the black and red draw counts always add up to
`n`. -/
lemma drawCounts_total (n : ℕ) (ω : ClockTrajectory) :
    (drawCounts n ω).1 + (drawCounts n ω).2 = n := by
  induction n with
  | zero =>
      -- Proof comment: initially no draw of either color has occurred.
      simp [drawCounts]
  | succ n ih =>
      -- Proof comment: each recursive step increments exactly one of the two counters.
      simp only [drawCounts]
      split_ifs <;> simp [ih, Nat.add_left_comm, Nat.add_comm]

/-- The next count update increments exactly the color selected by the
current draw comparison. -/
lemma drawCounts_succ
    (n : ℕ) (ω : ClockTrajectory) :
    drawCounts (n + 1) ω =
      if drawProcess n ω then
        ((drawCounts n ω).1 + 1, (drawCounts n ω).2)
      else
        ((drawCounts n ω).1, (drawCounts n ω).2 + 1) := by
  -- Proof comment: both definitions use the same next-arrival comparison, so unfolding aligns the
  -- recursive count update with the Boolean draw process.
  simp [drawCounts, drawProcess]

/-- Once the draw process is eventually black, the red count freezes and
the black count grows linearly from the freezing time onward. -/
lemma drawCounts_eq_of_eventuallyBlack
    (ω : ClockTrajectory) {N : ℕ}
    (hblack : ∀ n : ℕ, N ≤ n → drawProcess n ω = true) :
    ∀ k : ℕ,
      drawCounts (N + k) ω =
        ((drawCounts N ω).1 + k, (drawCounts N ω).2) := by
  intro k
  induction k with
  | zero =>
      -- Proof comment: at the freezing time, the counts are unchanged.
      simp
  | succ k ih =>
      -- Proof comment: every later step is black, so only the black counter increments.
      have hdraw : drawProcess (N + k) ω = true := hblack (N + k) (Nat.le_add_right _ _)
      have hstep := drawCounts_succ (N + k) ω
      rw [hdraw, ih] at hstep
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep

/-- Once the draw process is eventually red, the black count freezes and
the red count grows linearly from the freezing time onward. -/
lemma drawCounts_eq_of_eventuallyRed
    (ω : ClockTrajectory) {N : ℕ}
    (hred : ∀ n : ℕ, N ≤ n → drawProcess n ω = false) :
    ∀ k : ℕ,
      drawCounts (N + k) ω =
        ((drawCounts N ω).1, (drawCounts N ω).2 + k) := by
  intro k
  induction k with
  | zero =>
      -- Proof comment: at the freezing time, the counts are unchanged.
      simp
  | succ k ih =>
      -- Proof comment: every later step is red, so only the red counter increments.
      have hdraw : drawProcess (N + k) ω = false := hred (N + k) (Nat.le_add_right _ _)
      have hstep := drawCounts_succ (N + k) ω
      rw [hdraw, ih] at hstep
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hstep

/-- On a fixed Boolean prefix event, the recursive clock embedding has
already accumulated exactly the deterministic black/red draw counts encoded by that prefix. -/
lemma drawCounts_eq_of_mem_prefixEvent
    {n : ℕ} (x : Fin n → Bool) {ω : ClockTrajectory}
    (hω : ω ∈ prefixEvent drawProcess x) :
    drawCounts n ω = (blackCount x, n - blackCount x) := by
  induction n with
  | zero =>
      -- Proof comment: the empty prefix forces the initial count pair `(0, 0)`.
      simp [drawCounts, blackCount]
  | succ n ih =>
      let x0 : Fin n → Bool := fun i ↦ x i.castSucc
      have hx :
          x = Fin.snoc x0 (x (Fin.last n)) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp [x0]
        · intro j
          simp [x0]
      have hω0 : ω ∈ prefixEvent drawProcess x0 := by
        intro i
        exact hω i.castSucc
      have hcounts0 :
          drawCounts n ω = (blackCount x0, n - blackCount x0) :=
        ih x0 hω0
      have hlast : drawProcess n ω = x (Fin.last n) := hω (Fin.last n)
      have hstep :
          drawCounts (n + 1) ω =
            if x (Fin.last n) then
              (blackCount x0 + 1, n - blackCount x0)
            else
              (blackCount x0, n - blackCount x0 + 1) := by
        rw [drawCounts_succ, hcounts0, hlast]
      by_cases hlastb : x (Fin.last n) = true
      · -- Proof comment: a final black bit appends one black draw to the deterministic prefix
        -- state.
        have hcount :
            blackCount x = blackCount x0 + 1 := by
          rw [hx, hlastb]
          exact blackCount_snoc_true x0
        simp [hstep, hlastb, hcount, Nat.succ_sub_succ_eq_sub]
      · -- Proof comment: a final red bit leaves the black count unchanged and increments only the
        -- red counter.
        have hlastf : x (Fin.last n) = false := by
          cases hcolor : x (Fin.last n) with
          | false => rfl
          | true => cases (hlastb hcolor)
        have hcount :
            blackCount x = blackCount x0 := by
          rw [hx, hlastf]
          exact blackCount_snoc_false x0
        have hle : blackCount x0 ≤ n := blackCount_le x0
        simp [hstep, hlastf, hcount, Nat.succ_sub hle, Nat.add_comm]

/-- The total black-clock time of a two-color clock trajectory. -/
abbrev blackTotalTime : ClockTrajectory → ℝ≥0∞ :=
  colorTotalTime true

/-- The total red-clock time of a two-color clock trajectory. -/
abbrev redTotalTime : ClockTrajectory → ℝ≥0∞ :=
  colorTotalTime false

/-- The event that, from some time on, the merged draw
process keeps drawing only one fixed color. -/
@[expose] def eventuallySingleColorEvent : Set ClockTrajectory :=
  {ω | ∃ color : Bool, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → drawProcess n ω = color}

/-- The event that one color has a strictly smaller total clock time than the other. -/
@[expose] def oneColorFinishesFirstEvent : Set ClockTrajectory :=
  {ω | blackTotalTime ω < redTotalTime ω ∨
      redTotalTime ω < blackTotalTime ω}

/-- For strictly positive waiting times, if the draw process is eventually black, the red counter
freezes and every later black arrival still occurs before the next unseen red arrival. This forces
the total black clock time to stay strictly below the total red clock time. -/
lemma blackTotalTime_lt_of_eventuallyBlack
    (ω : ClockTrajectory)
    (hpos : ∀ color : Bool, ∀ n : ℕ, 0 < ω (color, n))
    {N : ℕ} (hblack : ∀ n : ℕ, N ≤ n → drawProcess n ω = true) :
    blackTotalTime ω < redTotalTime ω := by
  let frozenBlack := (drawCounts N ω).1
  let frozenRed := (drawCounts N ω).2
  have hcounts := drawCounts_eq_of_eventuallyBlack ω hblack
  have hmonoBlack :
      StrictMono (fun n : ℕ ↦ colorArrivalTime true n ω) :=
    colorArrivalTime_strictMono_of_pos true ω (hpos true)
  have htail :
      ∀ k : ℕ,
        colorArrivalTime true (frozenBlack + (k + 1)) ω <
          colorArrivalTime false (frozenRed + 1) ω := by
    intro k
    have hdraw : drawProcess (N + k) ω = true :=
      hblack (N + k) (Nat.le_add_right _ _)
    have hstep :
        colorArrivalTime true (((drawCounts (N + k) ω).1) + 1) ω <
          colorArrivalTime false (((drawCounts (N + k) ω).2) + 1) ω := by
      simpa [drawProcess] using hdraw
    simpa [hcounts k, frozenBlack, frozenRed, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hstep
  have hall :
      ∀ m : ℕ,
        colorArrivalTime true m ω <
          colorArrivalTime false (frozenRed + 1) ω := by
    intro m
    by_cases hm : m ≤ frozenBlack
    · have hbase :
          colorArrivalTime true frozenBlack ω <
            colorArrivalTime false (frozenRed + 1) ω := by
        exact lt_of_le_of_lt (hmonoBlack.monotone (Nat.le_succ _))
          (by simpa [frozenBlack, frozenRed] using htail 0)
      exact lt_of_le_of_lt (hmonoBlack.monotone hm) hbase
    · have htailIndex : frozenBlack + 1 ≤ m := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htailIndex
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, frozenBlack, frozenRed] using htail k
  have hupper :
      blackTotalTime ω ≤
        ENNReal.ofReal (colorArrivalTime false (frozenRed + 1) ω) := by
    rw [blackTotalTime, colorTotalTime_eq_iSup_arrivalTime]
    refine iSup_le ?_
    intro m
    exact ENNReal.ofReal_le_ofReal (le_of_lt (hall m))
  -- Proof comment: the frozen red counter gives a fixed next red arrival that bounds all black
  -- arrivals from above, while positivity makes that red arrival strictly smaller than the full red
  -- total time.
  exact lt_of_le_of_lt hupper <|
    colorArrivalTime_lt_totalTime_of_pos false ω (hpos false) (frozenRed + 1)

/-- For strictly positive waiting times, if the draw process is eventually red, the black counter
freezes and the symmetric arrival-time argument forces the total red clock time to stay strictly
below the total black clock time. -/
lemma redTotalTime_lt_of_eventuallyRed
    (ω : ClockTrajectory)
    (hpos : ∀ color : Bool, ∀ n : ℕ, 0 < ω (color, n))
    {N : ℕ} (hred : ∀ n : ℕ, N ≤ n → drawProcess n ω = false) :
    redTotalTime ω < blackTotalTime ω := by
  let frozenBlack := (drawCounts N ω).1
  let frozenRed := (drawCounts N ω).2
  have hcounts := drawCounts_eq_of_eventuallyRed ω hred
  have hmonoRed :
      StrictMono (fun n : ℕ ↦ colorArrivalTime false n ω) :=
    colorArrivalTime_strictMono_of_pos false ω (hpos false)
  have htail :
      ∀ k : ℕ,
        colorArrivalTime false (frozenRed + (k + 1)) ω ≤
          colorArrivalTime true (frozenBlack + 1) ω := by
    intro k
    have hdraw : drawProcess (N + k) ω = false :=
      hred (N + k) (Nat.le_add_right _ _)
    have hstep :
        colorArrivalTime false (((drawCounts (N + k) ω).2) + 1) ω ≤
          colorArrivalTime true (((drawCounts (N + k) ω).1) + 1) ω := by
      exact not_lt.mp (by simpa [drawProcess] using hdraw)
    simpa [hcounts k, frozenBlack, frozenRed, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hstep
  have hall :
      ∀ m : ℕ,
        colorArrivalTime false m ω ≤
          colorArrivalTime true (frozenBlack + 1) ω := by
    intro m
    by_cases hm : m ≤ frozenRed
    · have hbase :
          colorArrivalTime false frozenRed ω ≤
            colorArrivalTime true (frozenBlack + 1) ω := by
        exact le_trans (hmonoRed.monotone (Nat.le_succ _))
          (by simpa [frozenBlack, frozenRed] using htail 0)
      exact le_trans (hmonoRed.monotone hm) hbase
    · have htailIndex : frozenRed + 1 ≤ m := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htailIndex
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, frozenBlack, frozenRed] using htail k
  have hupper :
      redTotalTime ω ≤
        ENNReal.ofReal (colorArrivalTime true (frozenBlack + 1) ω) := by
    rw [redTotalTime, colorTotalTime_eq_iSup_arrivalTime]
    refine iSup_le ?_
    intro m
    exact ENNReal.ofReal_le_ofReal (hall m)
  -- Proof comment: after the black counter freezes, the next unseen black arrival becomes a fixed
  -- ceiling for all future red arrivals, and positivity upgrades that ceiling to a strict bound
  -- below the full black total time.
  exact lt_of_le_of_lt hupper <|
    colorArrivalTime_lt_totalTime_of_pos true ω (hpos true) (frozenBlack + 1)

/-- An eventual monochromatic tail forces one of the two total color
clock times to be strictly smaller than the other. -/
private lemma totalTime_lt_of_eventuallyColor
    (ω : ClockTrajectory)
    (hpos : ∀ color : Bool, ∀ n : ℕ, 0 < ω (color, n))
    (hevent : ω ∈ eventuallySingleColorEvent) :
    ω ∈ oneColorFinishesFirstEvent := by
  rcases hevent with ⟨color, N, hcolor⟩
  cases color with
  | false =>
      right
      exact redTotalTime_lt_of_eventuallyRed ω hpos hcolor
  | true =>
      left
      exact blackTotalTime_lt_of_eventuallyBlack ω hpos hcolor

/-- If the total black clock time is strictly smaller than the total
red clock time, then only finitely many red draws can occur, so the draw process is eventually
constantly black. -/
lemma eventuallyBlack_of_blackTotalTime_lt
    (ω : ClockTrajectory)
    (hlt : blackTotalTime ω < redTotalTime ω) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → drawProcess n ω = true := by
  rw [redTotalTime, colorTotalTime_eq_iSup_arrivalTime] at hlt
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
  cases k with
  | zero =>
      exfalso
      simp [colorArrivalTime, arrivalTime] at hk
  | succ m =>
      let redCount : ℕ → ℕ := fun n ↦ (drawCounts n ω).2
      have hred_mono : Monotone redCount := by
        refine monotone_nat_of_le_succ ?_
        intro n
        cases hdraw : drawProcess n ω with
        | false =>
            have hsnd : redCount (n + 1) = redCount n + 1 := by
              simpa [redCount, hdraw] using
                congrArg Prod.snd (drawCounts_succ n ω)
            rw [hsnd]
            exact Nat.le_succ _
        | true =>
            have hsnd : redCount (n + 1) = redCount n := by
              simpa [redCount, hdraw] using
                congrArg Prod.snd (drawCounts_succ n ω)
            rw [hsnd]
      have hbound : ∀ n : ℕ, redCount n ≤ m := by
        intro n
        induction n with
        | zero =>
            simp [redCount, drawCounts]
        | succ n ih =>
            cases hdraw : drawProcess n ω with
            | true =>
                have hsnd : redCount (n + 1) = redCount n := by
                  simpa [redCount, hdraw] using
                    congrArg Prod.snd (drawCounts_succ n ω)
                rw [hsnd]
                exact ih
            | false =>
                have hsnd : redCount (n + 1) = redCount n + 1 := by
                  simpa [redCount, hdraw] using
                    congrArg Prod.snd (drawCounts_succ n ω)
                rw [hsnd]
                have hm_ne : redCount n ≠ m := by
                  intro hm
                  have hblack_le :
                      ENNReal.ofReal
                          (colorArrivalTime true ((drawCounts n ω).1 + 1) ω) ≤
                        blackTotalTime ω := by
                    rw [blackTotalTime, colorTotalTime_eq_iSup_arrivalTime]
                    exact le_iSup
                      (fun j : ℕ ↦ ENNReal.ofReal (colorArrivalTime true j ω))
                      ((drawCounts n ω).1 + 1)
                  have hnot_lt :
                      ¬ colorArrivalTime true
                          ((drawCounts n ω).1 + 1) ω <
                        colorArrivalTime false
                          ((drawCounts n ω).2 + 1) ω := by
                    simpa [drawProcess] using hdraw
                  have hred_le_black :
                      ENNReal.ofReal
                          (colorArrivalTime false
                            ((drawCounts n ω).2 + 1) ω) ≤
                        ENNReal.ofReal
                          (colorArrivalTime true
                            ((drawCounts n ω).1 + 1) ω) := by
                    exact ENNReal.ofReal_le_ofReal (not_lt.mp hnot_lt)
                  have hred_gt_black :
                      blackTotalTime ω <
                        ENNReal.ofReal
                          (colorArrivalTime false
                            ((drawCounts n ω).2 + 1) ω) := by
                    simpa [redCount, hm] using hk
                  exact
                    (not_lt_of_ge (le_trans hred_le_black hblack_le)) hred_gt_black
                have hltm : redCount n < m := lt_of_le_of_ne ih hm_ne
                exact Nat.succ_le_of_lt hltm
      classical
      let M : ℕ := Nat.findGreatest (fun j : ℕ ↦ ∃ n : ℕ, redCount n = j) m
      have hM_exists : ∃ n : ℕ, redCount n = M := by
        refine Nat.findGreatest_spec (P := fun j : ℕ ↦ ∃ n : ℕ, redCount n = j) (m := 0) ?_ ?_
        · exact (Nat.zero_le m)
        · exact ⟨0, by simp [redCount, drawCounts]⟩
      obtain ⟨N, hN⟩ := hM_exists
      have hstable : ∀ n : ℕ, N ≤ n → redCount n = M := by
        intro n hn
        have hlow : M ≤ redCount n := by
          rw [← hN]
          exact hred_mono hn
        have hhigh : redCount n ≤ M := by
          exact Nat.le_findGreatest (P := fun j : ℕ ↦ ∃ n : ℕ, redCount n = j)
            (hbound n) ⟨n, rfl⟩
        exact le_antisymm hhigh hlow
      refine ⟨N, ?_⟩
      intro n hn
      cases hdraw : drawProcess n ω with
      | true =>
          rfl
      | false =>
          have hcount : redCount n = M := hstable n hn
          have hsnd : redCount (n + 1) = M + 1 := by
            simpa [redCount, hdraw, hcount] using
              congrArg Prod.snd (drawCounts_succ n ω)
          have hsnd' : redCount (n + 1) = M := hstable (n + 1) (le_trans hn (Nat.le_succ n))
          have : M + 1 = M := by
            simp [hsnd'] at hsnd
          omega

/-- If the total red clock time is strictly smaller than the total black
clock time, then only finitely many black draws can occur, so the draw process is eventually
constantly red. -/
lemma eventuallyRed_of_redTotalTime_lt
    (ω : ClockTrajectory)
    (hlt : redTotalTime ω < blackTotalTime ω) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → drawProcess n ω = false := by
  rw [blackTotalTime, colorTotalTime_eq_iSup_arrivalTime] at hlt
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
  cases k with
  | zero =>
      exfalso
      simp [colorArrivalTime, arrivalTime] at hk
  | succ m =>
      let blackCount : ℕ → ℕ := fun n ↦ (drawCounts n ω).1
      have hblack_mono : Monotone blackCount := by
        refine monotone_nat_of_le_succ ?_
        intro n
        cases hdraw : drawProcess n ω with
        | false =>
            have hfst : blackCount (n + 1) = blackCount n := by
              simpa [blackCount, hdraw] using
                congrArg Prod.fst (drawCounts_succ n ω)
            rw [hfst]
        | true =>
            have hfst : blackCount (n + 1) = blackCount n + 1 := by
              simpa [blackCount, hdraw] using
                congrArg Prod.fst (drawCounts_succ n ω)
            rw [hfst]
            exact Nat.le_succ _
      have hbound : ∀ n : ℕ, blackCount n ≤ m := by
        intro n
        induction n with
        | zero =>
            simp [blackCount, drawCounts]
        | succ n ih =>
            cases hdraw : drawProcess n ω with
            | false =>
                have hfst : blackCount (n + 1) = blackCount n := by
                  simpa [blackCount, hdraw] using
                    congrArg Prod.fst (drawCounts_succ n ω)
                rw [hfst]
                exact ih
            | true =>
                have hfst : blackCount (n + 1) = blackCount n + 1 := by
                  simpa [blackCount, hdraw] using
                    congrArg Prod.fst (drawCounts_succ n ω)
                rw [hfst]
                have hm_ne : blackCount n ≠ m := by
                  intro hm
                  have hred_le :
                      ENNReal.ofReal
                          (colorArrivalTime false
                            ((drawCounts n ω).2 + 1) ω) ≤
                        redTotalTime ω := by
                    rw [redTotalTime, colorTotalTime_eq_iSup_arrivalTime]
                    exact le_iSup
                      (fun j : ℕ ↦ ENNReal.ofReal (colorArrivalTime false j ω))
                      ((drawCounts n ω).2 + 1)
                  have hlt_draw :
                      colorArrivalTime true
                          ((drawCounts n ω).1 + 1) ω <
                        colorArrivalTime false
                          ((drawCounts n ω).2 + 1) ω := by
                    simpa [drawProcess] using hdraw
                  have hblack_lt_red :
                      ENNReal.ofReal
                          (colorArrivalTime true
                            ((drawCounts n ω).1 + 1) ω) <
                        ENNReal.ofReal
                          (colorArrivalTime false
                            ((drawCounts n ω).2 + 1) ω) := by
                    have hblack_nonneg :
                        0 ≤ colorArrivalTime true
                          ((drawCounts n ω).1 + 1) ω := by
                      simpa [colorArrivalTime, arrivalTime] using
                        (Finset.sum_nonneg fun i hi ↦ by
                          exact_mod_cast (show (0 : NNReal) ≤ ω (true, i) from bot_le))
                    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hblack_nonneg).2 hlt_draw
                  have hblack_gt_red :
                      redTotalTime ω <
                        ENNReal.ofReal
                          (colorArrivalTime true
                            ((drawCounts n ω).1 + 1) ω) := by
                    simpa [blackCount, hm] using hk
                  exact
                    (not_lt_of_ge (le_trans hred_le hblack_gt_red.le)) hblack_lt_red
                have hltm : blackCount n < m := lt_of_le_of_ne ih hm_ne
                exact Nat.succ_le_of_lt hltm
      classical
      let M : ℕ := Nat.findGreatest (fun j : ℕ ↦ ∃ n : ℕ, blackCount n = j) m
      have hM_exists : ∃ n : ℕ, blackCount n = M := by
        refine Nat.findGreatest_spec (P := fun j : ℕ ↦ ∃ n : ℕ, blackCount n = j) (m := 0) ?_ ?_
        · exact Nat.zero_le m
        · exact ⟨0, by simp [blackCount, drawCounts]⟩
      obtain ⟨N, hN⟩ := hM_exists
      have hstable : ∀ n : ℕ, N ≤ n → blackCount n = M := by
        intro n hn
        have hlow : M ≤ blackCount n := by
          rw [← hN]
          exact hblack_mono hn
        have hhigh : blackCount n ≤ M := by
          exact Nat.le_findGreatest (P := fun j : ℕ ↦ ∃ n : ℕ, blackCount n = j)
            (hbound n) ⟨n, rfl⟩
        exact le_antisymm hhigh hlow
      refine ⟨N, ?_⟩
      intro n hn
      cases hdraw : drawProcess n ω with
      | false =>
          rfl
      | true =>
          have hcount : blackCount n = M := hstable n hn
          have hfst : blackCount (n + 1) = M + 1 := by
            simpa [blackCount, hdraw, hcount] using
              congrArg Prod.fst (drawCounts_succ n ω)
          have hfst' : blackCount (n + 1) = M := hstable (n + 1) (le_trans hn (Nat.le_succ n))
          have : M + 1 = M := by
            simp [hfst'] at hfst
          omega

/-- For strictly positive clock increments, the draw process eventually uses one color
exactly when the two total clock times differ. -/
theorem mem_eventuallySingleColorEvent_iff
    (ω : ClockTrajectory)
    (hpos : ∀ color : Bool, ∀ n : ℕ, 0 < ω (color, n)) :
    ω ∈ eventuallySingleColorEvent ↔ ω ∈ oneColorFinishesFirstEvent :=
  by
    constructor
    · -- Proof comment: once one color is drawn forever, the opposite counter freezes, so the
      -- eventual tail bounds one total time strictly below the other.
      exact totalTime_lt_of_eventuallyColor ω hpos
    · -- Proof comment: once one color's total horizon lies strictly before the other's, the losing
      -- color can only be drawn finitely often; the bounded losing-color count then stabilizes, so
      -- every later draw must have the winning color.
      intro hfinish
      rcases hfinish with hblack | hred
      · rcases eventuallyBlack_of_blackTotalTime_lt ω hblack with ⟨N, hN⟩
        exact ⟨true, N, hN⟩
      · rcases eventuallyRed_of_redTotalTime_lt ω hred with ⟨N, hN⟩
        exact ⟨false, N, hN⟩

end ProbabilityTheory.WeightedPolyaUrn
