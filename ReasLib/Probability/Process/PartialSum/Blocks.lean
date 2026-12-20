/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Prefix and future blocks of partial sums

A cutoff sum on a finite tuple recovers the corresponding prefix of a
partial-sum process. Summing the coordinates from time `k` up to time
`n` exclusive recovers the difference of the partial sums at `n` and
`k`. Both tuple maps are measurable. If the first `n` increments are
independent and almost everywhere measurable, the prefix and remaining
tuples are independent.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17
  (supporting lemmas for the random-walk reflection argument).
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

noncomputable section

/-- The tuple-level prefix sum cut off at `j` inside a `k`-tuple. -/
@[expose] def prefixVec (k : ℕ) (z : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin k, (if (i : ℕ) < j then z i else 0)

-- Proof sketch: convert the `Fin k` sum to a sum over `range k`, then split that range at `j`.
/-- Evaluating the tuple-level prefix sum on the first `k` coordinates
recovers the original partial sum up to any `j ≤ k`. -/
lemma prefixVec_eq_partialSum (X : ℕ → Ω → ℝ) {j k : ℕ} (hj : j ≤ k) (ω : Ω) :
    prefixVec k (fun i : Fin k ↦ X i ω) j = partialSum X j ω := by
  -- Convert the finite tuple sum to the textbook `range` sum and then drop the zero tail.
  rw [prefixVec]
  calc
    ∑ i : Fin k, (if (i : ℕ) < j then X i ω else 0)
      = ∑ i ∈ Finset.range k, (if i < j then X i ω else 0) := by
          simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if i < j then X i ω else 0) k)
    _ = ∑ i ∈ Finset.range (j + (k - j)), (if i < j then X i ω else 0) := by
          simp [Nat.add_sub_of_le hj]
    _ = ∑ i ∈ Finset.range j, X i ω
          + ∑ i ∈ Finset.range (k - j), (if j + i < j then X (j + i) ω else 0) := by
          rw [Finset.sum_range_add]
          refine congrArg (fun x : ℝ ↦ x + _) ?_
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [Finset.mem_range.mp hi]
    _ = ∑ i ∈ Finset.range j, X i ω := by
          simp
    _ = partialSum X j ω := by
          rw [partialSum]

/-- Tuple-level prefix sums are measurable on the finite product space. -/
lemma measurable_prefixVec (k j : ℕ) :
    Measurable (fun z : Fin k → ℝ ↦ prefixVec k z j) := by
  -- Unfold the finite sum and use measurability of each coordinate projection.
  unfold prefixVec
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  by_cases hij : (i : ℕ) < j
  · simpa [hij] using measurable_pi_apply i
  · simp [hij]

/-- The tuple-level future block sum. -/
@[expose] def futureVecSum (m : ℕ) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, z i

-- Proof sketch: rewrite the future tuple as the `Ico k n` block and appeal to the tail-sum lemma.
/-- Summing the future `n - k` tuple coordinates gives the tail increment
`Sₙ - Sₖ`. -/
lemma futureVecSum_eq_tail_increment (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    futureVecSum (n - k) (fun i : Fin (n - k) ↦ X (k + i) ω) =
      partialSum X n ω - partialSum X k ω := by
  -- Reindex the future tuple sum as the `Ico k n` block appearing in `partialSum_sub_eq_sum_Ico`.
  rw [futureVecSum]
  calc
    ∑ i : Fin (n - k), X (k + i) ω
      = ∑ i ∈ Finset.range (n - k), X (k + i) ω := by
          simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ X (k + i) ω) (n - k))
    _ = ∑ i ∈ Finset.Ico k n, X i ω := by
          rw [Finset.sum_Ico_eq_sum_range]
    _ = partialSum X n ω - partialSum X k ω := by
          symm
          exact partialSum_sub_eq_sum_Ico X hk ω

/-- Summing the coordinates of a finite future block is measurable. -/
lemma measurable_futureVecSum (m : ℕ) :
    Measurable (fun z : Fin m → ℝ ↦ futureVecSum m z) := by
  -- Unfold the finite sum and use measurability of each coordinate projection.
  unfold futureVecSum
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  exact measurable_pi_apply i

/-- For independent, a.e.-measurable increments on the first `n` coordinates, the tuple of the
first `k` increments is independent of the tuple of the remaining `n - k` increments. -/
theorem iIndepFun.indepFun_prefix_future [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n)
    (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_meas : ∀ i : Fin n, AEMeasurable (X i) P) :
    IndepFun (fun ω ↦ fun i : Fin k ↦ X i ω)
      (fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω) P := by
  let pastIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)
  let futureIdx : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ k ≤ (i : ℕ))
  let pastCoord : Ω → pastIdx → ℝ := fun ω i ↦ X i ω
  let futureCoord : Ω → futureIdx → ℝ := fun ω i ↦ X i ω
  let pastToPrefix : (pastIdx → ℝ) → (Fin k → ℝ) := fun z i ↦
    z ⟨⟨i, lt_of_lt_of_le i.2 hk⟩, by
      simp [pastIdx, i.2]⟩
  let futureToSuffix : (futureIdx → ℝ) → (Fin (n - k) → ℝ) := fun z i ↦
    z ⟨⟨k + i, by
      omega⟩, by
      simp [futureIdx]⟩
  have hPastToPrefix : Measurable pastToPrefix := by
    -- Reindexing from the filtered past block to the raw `Fin k` tuple is coordinatewise
    -- evaluation at the matching past index.
    refine Measurable.of_eval fun i ↦ ?_
    let idx : pastIdx := ⟨⟨i, lt_of_lt_of_le i.2 hk⟩, by
      simp [pastIdx, i.2]⟩
    simpa [pastToPrefix, idx] using
      (measurable_pi_apply idx : Measurable fun z : pastIdx → ℝ ↦ z idx)
  have hFutureToSuffix : Measurable futureToSuffix := by
    -- The same coordinatewise evaluation reindexes the filtered future block to `Fin (n - k)`.
    refine Measurable.of_eval fun i ↦ ?_
    let idx : futureIdx := ⟨⟨k + i, by
      omega⟩, by
      simp [futureIdx]⟩
    simpa [futureToSuffix, idx] using
      (measurable_pi_apply idx : Measurable fun z : futureIdx → ℝ ↦ z idx)
  have hFiltered :
      IndepFun pastCoord futureCoord P := by
    have hdisj : Disjoint pastIdx futureIdx := by
      -- The index split is by strict inequality versus the complementary weak inequality.
      refine Finset.disjoint_left.mpr ?_
      intro i hiPast hiFuture
      simp only [pastIdx, futureIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hiPast hiFuture
      exact hiPast.not_ge hiFuture
    -- Independence of the filtered past and future coordinate blocks comes directly from
    -- `iIndepFun.indepFun_finset₀`.
    have hbase := hX_indep.indepFun_finset₀ pastIdx futureIdx hdisj hX_meas
    simpa [pastCoord, futureCoord] using hbase
  -- The reindexed filtered tuples are definitionally the prefix and future tuples.
  exact hFiltered.comp hPastToPrefix hFutureToSuffix

end

end ProbabilityTheory
