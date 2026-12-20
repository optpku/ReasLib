/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation.Stieltjes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted quadratic variation sums

The partition sums in this module weight each squared path increment
by the value of a real function at the left endpoint and truncate the
last increment at the time horizon. If a continuous path has continuous
dyadic quadratic variation, its weighted dyadic sums for a continuous
weight converge to the Lebesgue–Stieltjes integral against its bracket.
The proof passes from step weights to continuous weights by uniform
approximation on the time interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 21 and 25
  (applications to composition and the Itô formula).
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

/-- The dyadic weighted quadratic sum obtained by weighting each squared
increment of `G` with the left endpoint value of `w`. -/
def weightedDyadicSquareVariationSum
    (w : NNReal → ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum
    (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
    (fun k ↦
      w (TimePartition.dyadicPartitionSequence n k) *
        (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
          G (TimePartition.dyadicPartitionSequence n k)) ^ 2)

/-- The constant weight `1` recovers the usual dyadic square-variation
sum at exponent two. -/
lemma weightedDyadicSquareVariationSum_one_eq
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n =
      dyadic_p_variation_sum 2 G T n := by
  -- Proof comment: normalize both sides to the same finite sum of squared increments.
  rw [weightedDyadicSquareVariationSum, dyadic_p_variation_sum, partitionPVariationSum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp [sq_abs]

/-- The constant-weight dyadic quadratic sum is nonnegative term by term.
-/
lemma weightedDyadicSquareVariationSum_one_nonneg
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    0 ≤ weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
  -- Proof comment: each summand is a square, so the finite sum stays nonnegative.
  rw [weightedDyadicSquareVariationSum]
  refine Finset.sum_nonneg ?_
  intro k hk
  simpa using sq_nonneg
    (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      G (TimePartition.dyadicPartitionSequence n k))

/-- Specializing the weight to `1` recovers the defining convergence
already packaged in `HasSquareVariationAlong`. -/
lemma tendsto_weightedDyadicSquareVariationSum_one
    {VG : NNReal → ℝ} (hVG : HasSquareVariationAlong G VG) (T : NNReal) :
    Tendsto
      (weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T)
      atTop
      (nhds (VG T)) := by
  -- Proof comment: after collapsing the weight `1`, apply the defining dyadic convergence.
  have hone :
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T =
        dyadic_p_variation_sum 2 G T := by
    funext n
    exact weightedDyadicSquareVariationSum_one_eq G T n
  rw [hone]
  exact HasSquareVariationAlong.tendsto_partition_sum hVG T

/-- The constant-weight dyadic quadratic masses are eventually bounded by
`|VG T| + 1` once they converge to `VG T`. -/
lemma eventually_le_weightedDyadicSquareVariationSum_one_abs_add_one
    {VG : NNReal → ℝ} (hVG : HasSquareVariationAlong G VG) (T : NNReal) :
    ∀ᶠ n in atTop,
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n ≤
        |VG T| + 1 := by
  -- Proof comment: convergence to `VG T` eventually traps the nonnegative sums inside the radius-1
  -- ball around `VG T`, and `|VG T|` absorbs the center.
  have hconst :
      Tendsto
        (weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T)
        atTop
        (nhds (VG T)) :=
    tendsto_weightedDyadicSquareVariationSum_one hVG T
  filter_upwards [hconst (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
  have hball :
      |weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n - VG T| < 1 := by
    simpa [Metric.ball, Real.dist_eq] using hn
  have hupper :
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n < VG T + 1 := by
    have hright : weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n - VG T < 1 :=
      (abs_lt.mp hball).2
    linarith
  have hVG_abs : VG T + 1 ≤ |VG T| + 1 := by
    gcongr
    exact le_abs_self (VG T)
  exact le_of_lt (lt_of_lt_of_le hupper hVG_abs)

/-- The weighted dyadic quadratic sum is additive in the weight. -/
lemma weightedDyadicSquareVariationSum_add
    (g h : NNReal → ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    weightedDyadicSquareVariationSum (fun s ↦ g s + h s) G T n =
      weightedDyadicSquareVariationSum g G T n +
        weightedDyadicSquareVariationSum h G T n := by
  -- Proof comment: expand the defining sum and distribute the coefficient over each square.
  rw [weightedDyadicSquareVariationSum, weightedDyadicSquareVariationSum,
    weightedDyadicSquareVariationSum]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]

/-- Scaling the weight scales the weighted dyadic quadratic sum. -/
lemma weightedDyadicSquareVariationSum_const_mul
    (c : ℝ) (g : NNReal → ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    weightedDyadicSquareVariationSum (fun s ↦ c * g s) G T n =
      c * weightedDyadicSquareVariationSum g G T n := by
  -- Proof comment: factor the scalar `c` out of the defining dyadic finite sum.
  rw [weightedDyadicSquareVariationSum, weightedDyadicSquareVariationSum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  ring

/-- A constant weight is the constant multiple of the unweighted dyadic
quadratic mass. -/
lemma weightedDyadicSquareVariationSum_const
    (c : ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    weightedDyadicSquareVariationSum (fun _ ↦ c) G T n =
      c * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
  -- Proof comment: specialize the scalar-multiplication lemma to the constant function `1`.
  simpa using weightedDyadicSquareVariationSum_const_mul c (fun _ ↦ (1 : ℝ)) G T n

/-- The weighted dyadic quadratic sum commutes with a finite sum of
weights. -/
lemma weightedDyadicSquareVariationSum_finset_sum
    {ι : Type*} (s : Finset ι) (w : ι → NNReal → ℝ)
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    weightedDyadicSquareVariationSum
        (fun t ↦ Finset.sum s fun i ↦ w i t) G T n =
      Finset.sum s fun i ↦ weightedDyadicSquareVariationSum (w i) G T n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      -- Proof comment: the empty weight family gives the zero weighted sum on both sides.
      simp [weightedDyadicSquareVariationSum]
  | @insert i s hi ih =>
      -- Proof comment: peel off one weight and use additivity of the weighted dyadic sum.
      simp [Finset.sum_insert, hi, weightedDyadicSquareVariationSum_add, ih]

/-- If the indicator weight is the prefix
`Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence n j)) (fun _ ↦ 1)`, then the
weighted dyadic quadratic sum splits into the endpoint value plus a single boundary increment. -/
private lemma weightedDyadicSquareVariationSum_indicatorIcc_eq_endpointPlusBoundary
    (G : ContinuousMap NNReal ℝ) (n j : ℕ) (T : NNReal)
    (hjT : TimePartition.dyadicPartitionSequence n j < T) :
    weightedDyadicSquareVariationSum
        (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence n j))
          (fun _ ↦ (1 : ℝ))) G T n =
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
          (TimePartition.dyadicPartitionSequence n j) n +
        (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n j T) -
            G (TimePartition.dyadicPartitionSequence n j)) ^ 2 := by
  let term : ℕ → ℝ := fun k ↦
    Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence n j))
        (fun _ ↦ (1 : ℝ)) (TimePartition.dyadicPartitionSequence n k) *
      (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
          G (TimePartition.dyadicPartitionSequence n k)) ^ 2
  have hstrict : StrictMono (TimePartition.dyadicPartitionSequence n) :=
    TimePartition.dyadicPartitionSequence_isAdmissible.strictMono n
  have hjBound : j < partitionBoundIndex TimePartition.dyadicPartitionSequence n T :=
    (lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence n j T).mpr hjT
  have hboundEq :
      partitionBoundIndex TimePartition.dyadicPartitionSequence n
          (TimePartition.dyadicPartitionSequence n j) = j :=
    TimePartition.partitionBoundIndex_eq_of_dyadicPartitionPoint n j
  have htruncate :
      weightedDyadicSquareVariationSum
          (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence n j))
            (fun _ ↦ (1 : ℝ))) G T n =
        Finset.sum (Finset.range (j + 1)) term := by
    rw [weightedDyadicSquareVariationSum]
    have hsplit :
        Finset.sum (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
            term =
          Finset.sum (Finset.range (j + 1)) term +
            Finset.sum
              (Finset.Ico (j + 1) (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
              term := by
      symm
      exact Finset.sum_range_add_sum_Ico term (Nat.succ_le_of_lt hjBound)
    have htail :
        Finset.sum
            (Finset.Ico (j + 1) (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
            term = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hjk : j < k := by
        exact lt_of_lt_of_le (Nat.lt_succ_self j) (Finset.mem_Ico.mp hk).1
      have hnotmem :
          TimePartition.dyadicPartitionSequence n k ∉
            Set.Icc 0 (TimePartition.dyadicPartitionSequence n j) := by
        have hlt :
            TimePartition.dyadicPartitionSequence n j <
              TimePartition.dyadicPartitionSequence n k :=
          hstrict hjk
        simp [Set.mem_Icc, not_le_of_gt hlt]
      -- Proof comment: once the left endpoint lies strictly beyond the cutoff point, the
      -- indicator coefficient vanishes.
      simp [hnotmem]
    rw [hsplit, htail, add_zero]
  have hprefix :
      Finset.sum (Finset.range j) term =
        weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
          (TimePartition.dyadicPartitionSequence n j) n := by
    rw [weightedDyadicSquareVariationSum, hboundEq]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hklt : k < j := Finset.mem_range.mp hk
    have hk_mem :
        TimePartition.dyadicPartitionSequence n k ∈
          Set.Icc 0 (TimePartition.dyadicPartitionSequence n j) := by
      constructor
      · exact bot_le
      · exact hstrict.monotone (Nat.le_of_lt hklt)
    have hk1_le : k + 1 ≤ j := Nat.succ_le_of_lt hklt
    have hk1_le_endpoint :
        TimePartition.dyadicPartitionSequence n (k + 1) ≤
          TimePartition.dyadicPartitionSequence n j :=
      hstrict.monotone hk1_le
    have hk1_le_time :
        TimePartition.dyadicPartitionSequence n (k + 1) ≤ T :=
      le_trans hk1_le_endpoint (le_of_lt hjT)
    -- Proof comment: before the endpoint `P n j`, both truncations use the same successor.
    simp [term, hk_mem, partitionNextPointUpTo, min_eq_left hk1_le_endpoint,
      min_eq_left hk1_le_time]
  have hj_mem :
      TimePartition.dyadicPartitionSequence n j ∈
        Set.Icc 0 (TimePartition.dyadicPartitionSequence n j) := by
    constructor
    · exact bot_le
    · exact le_rfl
  -- Proof comment: split off the unique nonzero boundary contribution at the cutoff endpoint.
  calc
    weightedDyadicSquareVariationSum
        (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence n j))
          (fun _ ↦ (1 : ℝ))) G T n
        = Finset.sum (Finset.range (j + 1)) term := htruncate
    _ = Finset.sum (Finset.range j) term + term j := by
          rw [Finset.sum_range_succ]
    _ = weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
            (TimePartition.dyadicPartitionSequence n j) n +
          (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n j T) -
              G (TimePartition.dyadicPartitionSequence n j)) ^ 2 := by
          rw [hprefix]
          simp [term, hj_mem]

/-- After reindexing a coarse dyadic endpoint into a finer row, the
prefix-indicator weighted sum splits into the coarse endpoint value plus one boundary increment. -/
private lemma weightedDyadicSum_indicatorIcc_eq_coarseEndpointPlusBoundary
    (G : ContinuousMap NNReal ℝ) (m i n : ℕ) (T : NNReal)
    (hmn : m ≤ n) (hiT : TimePartition.dyadicPartitionSequence m i < T) :
    weightedDyadicSquareVariationSum
        (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence m i))
          (fun _ ↦ (1 : ℝ))) G T n =
      weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
          (TimePartition.dyadicPartitionSequence m i) n +
        (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n
              (2 ^ (n - m) * i) T) -
            G (TimePartition.dyadicPartitionSequence m i)) ^ 2 := by
  let j := 2 ^ (n - m) * i
  have hjEq : TimePartition.dyadicPartitionSequence n j =
      TimePartition.dyadicPartitionSequence m i :=
    TimePartition.dyadicRefinementIndex_spec m i n hmn
  have hjT : TimePartition.dyadicPartitionSequence n j < T := by
    simpa [j, hjEq] using hiT
  -- Proof comment: rewrite the coarse endpoint through its explicit dyadic refinement index.
  simpa [j, hjEq] using
    weightedDyadicSquareVariationSum_indicatorIcc_eq_endpointPlusBoundary
      G n j T hjT

/-- The canonical coarse staircase on `[0,T]` built from the `m`-th
dyadic row, written as a constant plus nested prefix indicators. -/
def dyadicCoarseIccStep
    (w : NNReal → ℝ) (m : ℕ) (T : NNReal) : NNReal → ℝ :=
  fun s ↦
    w (TimePartition.dyadicPartitionSequence m
        (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1)) +
      Finset.sum (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1))
        fun i ↦
          (w (TimePartition.dyadicPartitionSequence m i) -
              w (TimePartition.dyadicPartitionSequence m (i + 1))) *
            Set.indicator
          (Set.Icc 0 (TimePartition.dyadicPartitionSequence m (i + 1)))
          (fun _ ↦ (1 : ℝ)) s

/-- On `[0,T]`, the coarse dyadic staircase equals the weight sampled at
the predecessor dyadic endpoint of the evaluation time. -/
lemma dyadicCoarseIccStep_eq_partitionPredecessorValue
    (w : NNReal → ℝ) (m : ℕ) (T s : NNReal) (hsT : s ∈ Set.Icc 0 T) :
    dyadicCoarseIccStep w m T s = w (TimePartition.dyadicBoundaryPoint s m) := by
  let P := TimePartition.dyadicPartitionSequence
  let N := partitionBoundIndex P m T
  let q := partitionBoundIndex P m s
  have hstrict : StrictMono (P m) :=
    by simpa [P] using TimePartition.dyadicPartitionSequence_isAdmissible.strictMono m
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have hs0 : s = 0 := by
      have hle0 : s ≤ P m 0 := by
        simpa [q, hq] using le_partitionBoundIndex_time P m s
      have hs_le_zero : s ≤ 0 := by
        simpa [P, TimePartition.dyadicPartitionSequence] using hle0
      exact le_antisymm hs_le_zero hsT.1
    have hpred : TimePartition.dyadicBoundaryPoint s m = P m 0 := by
      simp [TimePartition.dyadicBoundaryPoint, P, q, hq]
    have hall :
        ∀ i ∈ Finset.range (N - 1),
          Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s = 1 := by
      intro i hi
      have hs_mem : s ∈ Set.Icc 0 (P m (i + 1)) := by
        subst hs0
        constructor
        · exact bot_le
        · exact bot_le
      simp [hs_mem]
    have hallTerm :
        ∀ i ∈ Finset.range (N - 1),
          (w (P m i) - w (P m (i + 1))) *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s =
            (w (P m i) - w (P m (i + 1))) := by
      intro i hi
      rw [hall i hi, mul_one]
    -- Proof comment: when `s = 0`, every prefix indicator is active and the staircase telescopes
    -- back to the initial endpoint value.
    calc
      dyadicCoarseIccStep w m T s
          = w (P m (N - 1)) +
              Finset.sum (Finset.range (N - 1)) (fun i ↦ w (P m i) - w (P m (i + 1))) := by
                rw [dyadicCoarseIccStep]
                simp only [P, N]
                congr 1
                refine Finset.sum_congr rfl ?_
                intro i hi
                exact hallTerm i hi
      _ = w (P m 0) := by
            rw [Finset.sum_range_sub']
            ring
      _ = w (TimePartition.dyadicBoundaryPoint s m) := by
            rw [hpred]
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, q = j + 1 := ⟨q - 1, (Nat.sub_add_cancel hq).symm⟩
    have hq_le_N : q ≤ N := by
      simpa [q, N, P] using TimePartition.dyadicPartitionBoundIndex_monotone m hsT.2
    have hj_lt_N : j < N := by
      have : j + 1 ≤ N := by
        simpa [hj] using hq_le_N
      exact lt_of_lt_of_le (Nat.lt_succ_self j) this
    have hj_le_Nm1 : j ≤ N - 1 := Nat.le_pred_of_lt hj_lt_N
    have hpred : TimePartition.dyadicBoundaryPoint s m = P m j := by
      simp [TimePartition.dyadicBoundaryPoint, P, q, hj]
    let term : ℕ → ℝ := fun i ↦
      (w (P m i) - w (P m (i + 1))) *
        Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s
    have hsplit :
        Finset.sum (Finset.range (N - 1)) term =
          Finset.sum (Finset.range j) term + Finset.sum (Finset.Ico j (N - 1)) term := by
      symm
      exact Finset.sum_range_add_sum_Ico term hj_le_Nm1
    have hleft :
        Finset.sum (Finset.range j) term = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hi_lt : i < j := Finset.mem_range.mp hi
      have hi_lt_q : i + 1 < q := by
        simpa [hj] using Nat.succ_lt_succ hi_lt
      have hi_time : P m (i + 1) < s :=
        (lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence m _ _).mp hi_lt_q
      have hnotmem : s ∉ Set.Icc 0 (P m (i + 1)) := by
        simp [Set.mem_Icc, not_le_of_gt hi_time]
      -- Proof comment: before the predecessor interval, the prefix indicators are off.
      simp [hnotmem]
    have hright :
        Finset.sum (Finset.Ico j (N - 1)) term =
          Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ w (P m i) - w (P m (i + 1))) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hq_time : s ≤ P m (j + 1) := by
        simpa [q, hj] using le_partitionBoundIndex_time P m s
      have hi_ge : j ≤ i := (Finset.mem_Ico.mp hi).1
      have hs_le : s ≤ P m (i + 1) := by
        refine le_trans hq_time ?_
        exact hstrict.monotone (Nat.succ_le_succ hi_ge)
      have hs_mem : s ∈ Set.Icc 0 (P m (i + 1)) := ⟨hsT.1, hs_le⟩
      -- Proof comment: from the predecessor interval onward, every prefix indicator is active.
      simp [term, hs_mem]
    have htail :
        Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ w (P m i) - w (P m (i + 1))) =
          w (P m j) - w (P m (N - 1)) := by
      rw [Finset.sum_Ico_eq_sub _ hj_le_Nm1, Finset.sum_range_sub', Finset.sum_range_sub']
      ring
    -- Proof comment: separating the off and on regions makes the remaining finite difference
    -- sum telescope to the predecessor endpoint value.
    calc
      dyadicCoarseIccStep w m T s
          = w (P m (N - 1)) + Finset.sum (Finset.range (N - 1)) term := by
              simp [dyadicCoarseIccStep, P, N, term]
      _ = w (P m (N - 1)) +
            (Finset.sum (Finset.range j) term + Finset.sum (Finset.Ico j (N - 1)) term) := by
              rw [hsplit]
      _ = w (P m (N - 1)) + Finset.sum (Finset.Ico j (N - 1)) term := by
              simp [hleft]
      _ = w (P m (N - 1)) +
            Finset.sum (Finset.Ico j (N - 1)) (fun i ↦ w (P m i) - w (P m (i + 1))) := by
              rw [hright]
      _ = w (P m j) := by
            rw [htail]
            ring
      _ = w (TimePartition.dyadicBoundaryPoint s m) := by
            rw [hpred]

/-- Some coarse dyadic staircase uniformly approximates a continuous
weight on `[0,T]`. -/
lemma exists_dyadicCoarseIccStep_uniformApprox
    (w : NNReal → ℝ) (hw : Continuous w)
    (T : NNReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ s ∈ Set.Icc 0 T, |w s - dyadicCoarseIccStep w m T s| ≤ ε := by
  have hUC :
      UniformContinuousOn w (Set.Icc 0 T) :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).uniformContinuousOn_of_continuous
      hw.continuousOn
  rcases (Metric.uniformContinuousOn_iff_le.mp hUC) ε hε with ⟨δ, hδ, hδclose⟩
  have hmesh :
      ∀ᶠ m in atTop,
        partitionMesh TimePartition.dyadicPartitionSequence m ≤ ENNReal.ofReal δ := by
    rcases
        (ENNReal.tendsto_atTop_zero.mp
          TimePartition.tendsto_partitionMesh_dyadicPartitionSequence)
          (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) with
      ⟨M, hM⟩
    exact Filter.eventually_atTop.2 ⟨M, hM⟩
  rcases Filter.eventually_atTop.1 hmesh with ⟨m, hm⟩
  have hm0 :
      partitionMesh TimePartition.dyadicPartitionSequence m ≤ ENNReal.ofReal δ :=
    hm m le_rfl
  refine ⟨m, ?_⟩
  intro s hs
  have hpred_mem : TimePartition.dyadicBoundaryPoint s m ∈ Set.Icc 0 T := by
    constructor
    · exact bot_le
    · exact le_trans (dyadicPartitionPredecessorPoint_le_time m s) hs.2
  have hpred_dist :
      dist s (TimePartition.dyadicBoundaryPoint s m) ≤ δ := by
    have hedist :
        edist s (TimePartition.dyadicBoundaryPoint s m) ≤
          partitionMesh TimePartition.dyadicPartitionSequence m := by
      simpa [edist_comm] using dyadicPartitionPredecessorPointWithinMesh m s
    have hedist' :
        edist s (TimePartition.dyadicBoundaryPoint s m) ≤ ENNReal.ofReal δ :=
      le_trans hedist hm0
    exact
      (ENNReal.ofReal_le_ofReal_iff hδ.le).mp
        (by simpa [edist_dist] using hedist')
  have hclose :
      dist (w s) (w (TimePartition.dyadicBoundaryPoint s m)) ≤ ε :=
    hδclose s hs (TimePartition.dyadicBoundaryPoint s m) hpred_mem hpred_dist
  -- Proof comment: the staircase value is exactly the predecessor-point sample, and that sample
  -- stays within one dyadic mesh width of the evaluation time.
  simpa [Real.dist_eq, dyadicCoarseIccStep_eq_partitionPredecessorValue w m T s hs] using hclose

/-- The clipped successor of a coarse dyadic endpoint converges back to
that endpoint, so the corresponding boundary square vanishes. -/
private lemma tendsto_coarseDyadicEndpoint_boundaryIncrementSq_zero
    (G : ContinuousMap NNReal ℝ) (m i : ℕ) (T : NNReal)
    (hiT : TimePartition.dyadicPartitionSequence m i < T) :
    Tendsto
      (fun n : ℕ ↦
        (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n
              (2 ^ (n - m) * i) T) -
            G (TimePartition.dyadicPartitionSequence m i)) ^ 2)
      atTop
      (nhds 0) := by
  let P := TimePartition.dyadicPartitionSequence
  let q : ℕ → NNReal := fun n ↦
    if hmn : m ≤ n then
      partitionNextPointUpTo P n (2 ^ (n - m) * i) T
    else
      P m i
  have hq :
      Tendsto q atTop (nhds (P m i)) := by
    rw [tendsto_iff_edist_tendsto_0]
    -- Proof comment: after row `m`, every clipped successor stays within one dyadic mesh width of
    -- the coarse endpoint, and the dyadic mesh tends to `0`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      TimePartition.tendsto_partitionMesh_dyadicPartitionSequence
      (fun n ↦ bot_le) ?_
    intro n
    by_cases hmn : m ≤ n
    · simpa [q, P, hmn, edist_comm] using
        TimePartition.edist_coarseDyadicEndpoint_clippedNext_le_mesh m i n T hmn hiT
    · simp [q, P, hmn]
  have hGq :
      Tendsto (fun n : ℕ ↦ G (q n)) atTop (nhds (G (P m i))) :=
    let hGcontAt : ContinuousAt G (P m i) := G.continuous.continuousAt
    hGcontAt.tendsto.comp hq
  have hdiff :
      Tendsto (fun n : ℕ ↦ G (q n) - G (P m i)) atTop (nhds 0) := by
    -- Proof comment: continuity of the path turns endpoint convergence into vanishing increments.
    have hconst :
        Tendsto (fun _ : ℕ ↦ G (P m i)) atTop (nhds (G (P m i))) :=
      tendsto_const_nhds
    simpa using hGq.sub hconst
  have hsq :
      Tendsto (fun n : ℕ ↦ (G (q n) - G (P m i)) ^ 2) atTop (nhds 0) := by
    -- Proof comment: squaring preserves the convergence of the boundary increment to `0`.
    simpa [pow_two] using hdiff.mul hdiff
  have hevent :
      (fun n : ℕ ↦ (G (q n) - G (P m i)) ^ 2) =ᶠ[atTop]
        (fun n : ℕ ↦
          (G (partitionNextPointUpTo P n (2 ^ (n - m) * i) T) -
              G (P m i)) ^ 2) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    simp [q, P, hmn]
  exact Tendsto.congr' hevent hsq

/-- The weighted dyadic sum for a single prefix indicator converges to
the matching endpoint value of the square-variation path. -/
lemma tendsto_weightedDyadicSquareVariationSum_indicatorIcc
    {VG : NNReal → ℝ} (hVG : HasSquareVariationAlong G VG)
    (m i : ℕ) (T : NNReal)
    (hiT : TimePartition.dyadicPartitionSequence m i < T) :
    Tendsto
      (fun n : ℕ ↦
        weightedDyadicSquareVariationSum
          (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence m i))
            (fun _ ↦ (1 : ℝ))) G T n)
      atTop
      (nhds (VG (TimePartition.dyadicPartitionSequence m i))) := by
  have hendpoint :
      Tendsto
        (fun n : ℕ ↦
          weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
            (TimePartition.dyadicPartitionSequence m i) n)
        atTop
        (nhds (VG (TimePartition.dyadicPartitionSequence m i))) :=
    tendsto_weightedDyadicSquareVariationSum_one hVG
      (TimePartition.dyadicPartitionSequence m i)
  have hboundary :
      Tendsto
        (fun n : ℕ ↦
          (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n
                (2 ^ (n - m) * i) T) -
              G (TimePartition.dyadicPartitionSequence m i)) ^ 2)
        atTop
        (nhds 0) :=
    tendsto_coarseDyadicEndpoint_boundaryIncrementSq_zero G m i T hiT
  have hsplit :
      (fun n : ℕ ↦
        weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G
            (TimePartition.dyadicPartitionSequence m i) n +
          (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n
                (2 ^ (n - m) * i) T) -
              G (TimePartition.dyadicPartitionSequence m i)) ^ 2) =ᶠ[atTop]
        (fun n : ℕ ↦
          weightedDyadicSquareVariationSum
            (Set.indicator (Set.Icc 0 (TimePartition.dyadicPartitionSequence m i))
              (fun _ ↦ (1 : ℝ))) G T n) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    symm
    exact
      weightedDyadicSum_indicatorIcc_eq_coarseEndpointPlusBoundary
        G m i n T hmn hiT
  -- Proof comment: the indicator weight is the endpoint constant-weight sum plus one boundary
  -- square, and that boundary square tends to `0`.
  simpa using Tendsto.congr' hsplit (hendpoint.add hboundary)

/-- The coarse dyadic `Set.Icc`-staircase weight has the expected limit
as a finite linear combination of endpoint square-variation values. -/
lemma tendsto_weightedDyadicSquareVariationSum_coarseIccStep_linearCombination
    (w : NNReal → ℝ) {VG : NNReal → ℝ}
    (hVG : HasSquareVariationAlong G VG)
    (m : ℕ) (T : NNReal) :
    Tendsto
      (fun n : ℕ ↦ weightedDyadicSquareVariationSum (dyadicCoarseIccStep w m T) G T n)
      atTop
      (nhds
        (w (TimePartition.dyadicPartitionSequence m
              (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1)) * VG T +
          Finset.sum
            (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1))
            fun i ↦
              (w (TimePartition.dyadicPartitionSequence m i) -
                  w (TimePartition.dyadicPartitionSequence m (i + 1))) *
                VG (TimePartition.dyadicPartitionSequence m (i + 1)))) := by
  let P := TimePartition.dyadicPartitionSequence
  let N := partitionBoundIndex P m T
  let cLast : ℝ := w (P m (N - 1))
  let coeff : ℕ → ℝ := fun i ↦ w (P m i) - w (P m (i + 1))
  let indicatorWeight : ℕ → NNReal → ℝ := fun i s ↦
    coeff i * Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s
  have hconst :
      Tendsto
        (fun n : ℕ ↦
          cLast * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n)
        atTop
        (nhds (cLast * VG T)) := by
    -- Proof comment: the constant part of the staircase uses the known constant-weight
    -- convergence of the dyadic square-variation sums.
    simpa [cLast] using
      tendsto_const_nhds.mul (tendsto_weightedDyadicSquareVariationSum_one hVG T)
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              weightedDyadicSquareVariationSum
                (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) G T n)
        atTop
        (nhds
          (Finset.sum (Finset.range (N - 1)) fun i ↦ coeff i * VG (P m (i + 1)))) := by
    -- Proof comment: each prefix-indicator term converges to the matching endpoint value, and a
    -- finite sum preserves convergence.
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    have hi_succ_lt : i + 1 < (N - 1) + 1 := Nat.succ_lt_succ hi_lt
    have hN : 0 < N := by
      exact lt_of_lt_of_le (Nat.zero_lt_succ i)
        (le_trans (Nat.succ_le_of_lt hi_lt) (Nat.sub_le _ _))
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    have hi' : i + 1 < N := by
      simpa [hN_eq] using hi_succ_lt
    have hiT : P m (i + 1) < T :=
      (lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence m _ _).mp hi'
    simpa [coeff] using
      tendsto_const_nhds.mul
        (tendsto_weightedDyadicSquareVariationSum_indicatorIcc hVG m (i + 1) T hiT)
  have hsumRewrite :
      ∀ n : ℕ,
        weightedDyadicSquareVariationSum
            (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) G T n =
          Finset.sum (Finset.range (N - 1)) fun i ↦
            weightedDyadicSquareVariationSum (indicatorWeight i) G T n := by
    intro n
    -- Proof comment: the weighted dyadic quadratic sum is linear in finite sums of weights.
    rw [weightedDyadicSquareVariationSum_finset_sum]
  have hcoeffRewrite :
      ∀ n : ℕ,
        (Finset.sum (Finset.range (N - 1)) fun i ↦
            weightedDyadicSquareVariationSum (indicatorWeight i) G T n) =
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              weightedDyadicSquareVariationSum
                (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) G T n := by
    intro n
    -- Proof comment: factor the scalar coefficient out of each indicator summand.
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [weightedDyadicSquareVariationSum_const_mul]
  -- Proof comment: rewrite the staircase weight into its constant part plus the finite indicator
  -- family, then combine the two convergence statements above.
  convert hconst.add hsum using 1
  ext n
  calc
    weightedDyadicSquareVariationSum (dyadicCoarseIccStep w m T) G T n =
        weightedDyadicSquareVariationSum (fun _ ↦ cLast) G T n +
          weightedDyadicSquareVariationSum
            (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) G T n := by
      change
        weightedDyadicSquareVariationSum
            (fun s ↦ (fun _ ↦ cLast) s +
              Finset.sum (Finset.range (N - 1)) (fun i ↦ indicatorWeight i s)) G T n =
          weightedDyadicSquareVariationSum (fun _ ↦ cLast) G T n +
            weightedDyadicSquareVariationSum
              (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) G T n
      simpa [dyadicCoarseIccStep, P, N, cLast, coeff, indicatorWeight] using
        weightedDyadicSquareVariationSum_add
          (fun _ ↦ cLast)
          (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s)
          G T n
    _ =
        cLast * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n +
          weightedDyadicSquareVariationSum
            (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) G T n := by
      rw [weightedDyadicSquareVariationSum_const]
    _ =
        cLast * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            weightedDyadicSquareVariationSum (indicatorWeight i) G T n := by
      rw [hsumRewrite n]
    _ =
        cLast * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              weightedDyadicSquareVariationSum
                (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) G T n := by
      rw [hcoeffRewrite n]

/-- A uniform coefficient bound on `[0,T]` controls the difference of the
corresponding weighted dyadic quadratic sums by the unweighted quadratic mass. -/
lemma abs_sub_weightedDyadicSquareVariationSum_le
    (g h : NNReal → ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (ε : ℝ)
    (hε : ∀ s ∈ Set.Icc 0 T, |g s - h s| ≤ ε)
    (n : ℕ) :
    |weightedDyadicSquareVariationSum g G T n -
        weightedDyadicSquareVariationSum h G T n| ≤
      ε * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
  have hrewrite :
      weightedDyadicSquareVariationSum g G T n -
          weightedDyadicSquareVariationSum h G T n =
        Finset.sum (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            (g (TimePartition.dyadicPartitionSequence n k) -
                h (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
    -- Proof comment: rewrite the difference of weighted sums as one sum with coefficient `g - h`.
    rw [weightedDyadicSquareVariationSum, weightedDyadicSquareVariationSum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    ring
  calc
    |weightedDyadicSquareVariationSum g G T n -
        weightedDyadicSquareVariationSum h G T n|
        = |Finset.sum
            (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
            (fun k ↦
              (g (TimePartition.dyadicPartitionSequence n k) -
                  h (TimePartition.dyadicPartitionSequence n k)) *
                (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                    G (TimePartition.dyadicPartitionSequence n k)) ^ 2)| := by
            rw [hrewrite]
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            |(g (TimePartition.dyadicPartitionSequence n k) -
                h (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2|) := by
      exact
        Finset.abs_sum_le_sum_abs
          (fun k ↦
            (g (TimePartition.dyadicPartitionSequence n k) -
                h (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2)
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
    _ = Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            |g (TimePartition.dyadicPartitionSequence n k) -
                h (TimePartition.dyadicPartitionSequence n k)| *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hsquare_nonneg :
          0 ≤
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                G (TimePartition.dyadicPartitionSequence n k)) ^ 2 := by
        exact
          sq_nonneg
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              G (TimePartition.dyadicPartitionSequence n k))
      rw [abs_mul, abs_of_nonneg hsquare_nonneg]
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
          (fun k ↦
            ε *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2) := by
      -- Proof comment: apply the uniform coefficient bound at every dyadic left endpoint in
      -- `Set.Icc 0 T`.
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk' : k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T :=
        Finset.mem_range.mp hk
      have hk_mem :
          TimePartition.dyadicPartitionSequence n k ∈ Set.Icc 0 T :=
        TimePartition.dyadicPoint_mem_Icc_of_lt_boundIndex n k T hk'
      have hpoint :
          |g (TimePartition.dyadicPartitionSequence n k) -
              h (TimePartition.dyadicPartitionSequence n k)| ≤ ε :=
        hε _ hk_mem
      have hsquare_nonneg :
          0 ≤
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                G (TimePartition.dyadicPartitionSequence n k)) ^ 2 := by
        exact
          sq_nonneg
            (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              G (TimePartition.dyadicPartitionSequence n k))
      have habs :
          |(g (TimePartition.dyadicPartitionSequence n k) -
                h (TimePartition.dyadicPartitionSequence n k)) *
              (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (TimePartition.dyadicPartitionSequence n k)) ^ 2|
            =
              |g (TimePartition.dyadicPartitionSequence n k) -
                  h (TimePartition.dyadicPartitionSequence n k)| *
                (G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                    G (TimePartition.dyadicPartitionSequence n k)) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hsquare_nonneg]
      simpa [habs] using mul_le_mul_of_nonneg_right hpoint hsquare_nonneg
    _ = ε * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
      -- Proof comment: factor out the constant coefficient and recover the unweighted mass.
      rw [weightedDyadicSquareVariationSum, Finset.mul_sum]
      simp only [one_mul]

/-- The coarse dyadic `Set.Icc`-staircase integrates against the
canonical Stieltjes measure of `VG` to the same finite linear combination that appears in its
dyadic-sum convergence formula. -/
private lemma dyadicSetIntegral_coarseIccStep_eq_linearCombination
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG)
    (w : NNReal → ℝ) (m : ℕ) (T : NNReal) :
    ∫ s in Set.Icc 0 T, dyadicCoarseIccStep w m T s ∂(squareVariationStieltjesMeasure hVG) =
      w (TimePartition.dyadicPartitionSequence m
            (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1)) * VG T +
        Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence m T - 1))
          fun i ↦
            (w (TimePartition.dyadicPartitionSequence m i) -
                w (TimePartition.dyadicPartitionSequence m (i + 1))) *
              VG (TimePartition.dyadicPartitionSequence m (i + 1)) := by
  let P := TimePartition.dyadicPartitionSequence
  let N := partitionBoundIndex P m T
  let cLast : ℝ := w (P m (N - 1))
  let coeff : ℕ → ℝ := fun i ↦ w (P m i) - w (P m (i + 1))
  have hτ :
      ∀ i ∈ Finset.range (N - 1), P m (i + 1) ≤ T := by
    intro i hi
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    have hi_succ_lt : i + 1 < (N - 1) + 1 := Nat.succ_lt_succ hi_lt
    have hN : 0 < N := by
      exact lt_of_lt_of_le (Nat.zero_lt_succ i)
        (le_trans (Nat.succ_le_of_lt hi_lt) (Nat.sub_le _ _))
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    have hi' : i + 1 < N := by
      simpa [hN_eq] using hi_succ_lt
    exact le_of_lt ((lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence m _ _).mp hi')
  -- Proof comment: `dyadicCoarseIccStep` is exactly the finite prefix-step integrand already handled
  -- by the previous lemma.
  simpa [dyadicCoarseIccStep, P, N, cLast, coeff] using
    setIntegral_prefixStep_eq_linearCombination
      (hVG := hVG)
      (S := Finset.range (N - 1))
      (τ := fun i ↦ P m (i + 1))
      (a := coeff)
      (c := cLast)
      T hτ

/-- A continuous weight on `Set.Icc 0 T` is the limit of the weighted
dyadic quadratic sums against the canonical square-variation Stieltjes measure. -/
lemma tendsto_weightedDyadicSquareVariationSum_of_continuous
    (w : NNReal → ℝ) (hw : Continuous w)
    {VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG) :
    ∀ T : NNReal,
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum w G T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG))) := by
  intro T
  let B : ℝ := |VG T| + 1
  have hBpos : 0 < B := by
    -- Proof comment: the radius `|VG T| + 1` is strictly positive, so it safely normalizes the
    -- three error terms in the coarse-step approximation.
    dsimp [B]
    linarith [abs_nonneg (VG T)]
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let δ : ℝ := ε / (3 * B)
  have hδpos : 0 < δ := by
    -- Proof comment: the coarse-step approximation error is a positive fraction of `ε`.
    dsimp [δ]
    positivity
  rcases exists_dyadicCoarseIccStep_uniformApprox w hw T hδpos with ⟨m, hm⟩
  let q : NNReal → ℝ := dyadicCoarseIccStep w m T
  have hcoarse :
      Tendsto
        (fun n ↦ weightedDyadicSquareVariationSum q G T n)
        atTop
        (nhds (∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG))) := by
    -- Proof comment: the finite staircase weight is already covered by the explicit linear-
    -- combination convergence theorem.
    simpa [q, dyadicSetIntegral_coarseIccStep_eq_linearCombination, hVG] using
      tendsto_weightedDyadicSquareVariationSum_coarseIccStep_linearCombination
        (G := G) w hVG m T
  have hmassBound :
      ∀ᶠ n in atTop,
        |weightedDyadicSquareVariationSum w G T n -
            weightedDyadicSquareVariationSum q G T n| ≤
          δ * B := by
    filter_upwards [eventually_le_weightedDyadicSquareVariationSum_one_abs_add_one hVG T] with
      n hn
    have hstep :
        |weightedDyadicSquareVariationSum w G T n -
            weightedDyadicSquareVariationSum q G T n| ≤
          δ * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := by
      -- Proof comment: the uniform approximation on `[0,T]` turns coefficient error into a
      -- dyadic-mass error.
      exact abs_sub_weightedDyadicSquareVariationSum_le w q G T δ hm n
    have hδnonneg : 0 ≤ δ := le_of_lt hδpos
    calc
      |weightedDyadicSquareVariationSum w G T n -
          weightedDyadicSquareVariationSum q G T n|
          ≤ δ * weightedDyadicSquareVariationSum (fun _ ↦ (1 : ℝ)) G T n := hstep
      _ ≤ δ * B := by
            exact mul_le_mul_of_nonneg_left hn hδnonneg
  have hVG_nonneg : 0 ≤ VG T := by
    -- Proof comment: every square-variation witness is monotone from `0`, so its values are
    -- nonnegative.
    obtain ⟨hzero, hmonoVG⟩ := HasSquareVariationAlong.zero_and_monotone hVG
    rw [← hzero]
    exact hmonoVG bot_le
  have hIntegralApprox :
      |∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
        δ * VG T := by
    let ν : Measure NNReal := (squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)
    have hq_integrable : Integrable q ν := by
      -- Proof comment: the coarse staircase is a finite sum of constant and indicator terms over
      -- a finite-mass restricted measure.
      dsimp [q, dyadicCoarseIccStep]
      refine (integrableOn_const (squareVariationStieltjesMeasure_Icc_lt_top hVG T)).add ?_
      refine integrable_finsetSum _ ?_
      intro i hi
      have hone : Integrable (fun _ : NNReal ↦ (1 : ℝ)) ν :=
        integrableOn_const (squareVariationStieltjesMeasure_Icc_lt_top hVG T)
      exact (hone.indicator measurableSet_Icc).const_mul _
    have hw_integrable : Integrable w ν := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
      have hbound_w :
          ∀ᵐ s ∂ν, ‖w s‖ ≤ C := by
        filter_upwards [MeasureTheory.ae_restrict_mem (μ := squareVariationStieltjesMeasure hVG)
          measurableSet_Icc] with s hs
        exact hC s hs
      -- Proof comment: on the finite restricted measure, boundedness on the compact interval
      -- `Set.Icc 0 T` is enough for integrability.
      exact Measure.integrableOn_of_bounded (squareVariationStieltjesMeasure_Icc_lt_top hVG T)
        hw.aestronglyMeasurable hbound_w
    have hboundν :
        ∀ᵐ s ∂ν, ‖q s - w s‖ ≤ δ := by
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := squareVariationStieltjesMeasure hVG)
        measurableSet_Icc] with s hs
      simpa [Real.norm_eq_abs, abs_sub_comm] using hm s hs
    have hnorm :
        ‖∫ s, (q s - w s) ∂ν‖ ≤ δ * ν.real Set.univ := by
      have hδ_integrable : Integrable (fun _ : NNReal ↦ δ) ν :=
        integrableOn_const (squareVariationStieltjesMeasure_Icc_lt_top hVG T)
      calc
        ‖∫ s, (q s - w s) ∂ν‖ ≤ ∫ _ : NNReal, δ ∂ν :=
          norm_integral_le_of_norm_le hδ_integrable hboundν
        _ = δ * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
    have hrewrite :
        ∫ s, (q s - w s) ∂ν =
          ∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
            ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG) := by
      simp [ν, MeasureTheory.integral_sub hq_integrable hw_integrable]
    have hmass :
        ν.real Set.univ = VG T := by
      simpa [ν] using dyadicSquareVariationMeasure_real_Icc_eq hVG T
    simpa [Real.norm_eq_abs, hrewrite, hmass] using hnorm
  have hVG_le_B : VG T ≤ B := by
    -- Proof comment: `B = |VG T| + 1` dominates the endpoint square-variation value.
    dsimp [B]
    linarith [le_abs_self (VG T)]
  have hδB : δ * B = ε / 3 := by
    have hB_ne : B ≠ 0 := ne_of_gt hBpos
    calc
      δ * B = (ε / (3 * B)) * B := by rfl
      _ = ε / 3 := by
            field_simp [hB_ne]
  have hIntegralApprox' :
      |∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
        ε / 3 := by
    calc
      |∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
          δ * VG T := hIntegralApprox
      _ ≤ δ * B := by
            exact mul_le_mul_of_nonneg_left hVG_le_B (le_of_lt hδpos)
      _ = ε / 3 := hδB
  have hmassBound' :
      ∀ᶠ n in atTop,
        |weightedDyadicSquareVariationSum w G T n -
            weightedDyadicSquareVariationSum q G T n| ≤
          ε / 3 := by
    filter_upwards [hmassBound] with n hn
    simpa [hδB] using hn
  have hcoarse' :
      ∀ᶠ n in atTop,
        |weightedDyadicSquareVariationSum q G T n -
            ∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG)| <
          ε / 3 := by
    -- Proof comment: the staircase-weighted dyadic sums converge directly to the matching
    -- staircase integral.
    simpa [Real.dist_eq] using Metric.tendsto_atTop.1 hcoarse (ε / 3) (by positivity)
  rcases Filter.eventually_atTop.1 hmassBound' with ⟨N₁, hN₁⟩
  rcases Filter.eventually_atTop.1 hcoarse' with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hnMass : |weightedDyadicSquareVariationSum w G T n -
      weightedDyadicSquareVariationSum q G T n| ≤ ε / 3 :=
    hN₁ n (le_of_max_le_left hn)
  have hnCoarse : |weightedDyadicSquareVariationSum q G T n -
      ∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG)| < ε / 3 :=
    hN₂ n (le_of_max_le_right hn)
  have htri₁ :
      |weightedDyadicSquareVariationSum w G T n -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
        |weightedDyadicSquareVariationSum w G T n -
            weightedDyadicSquareVariationSum q G T n| +
          |weightedDyadicSquareVariationSum q G T n -
              ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| := by
    exact abs_sub_le _ _ _
  have htri₂ :
      |weightedDyadicSquareVariationSum q G T n -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
        |weightedDyadicSquareVariationSum q G T n -
            ∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG)| +
          |∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
              ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| := by
    exact abs_sub_le _ _ _
  have htri :
      |weightedDyadicSquareVariationSum w G T n -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| ≤
        |weightedDyadicSquareVariationSum w G T n -
            weightedDyadicSquareVariationSum q G T n| +
          |weightedDyadicSquareVariationSum q G T n -
              ∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG)| +
          |∫ s in Set.Icc 0 T, q s ∂(squareVariationStieltjesMeasure hVG) -
              ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| := by
    linarith
  have hfinal :
      |weightedDyadicSquareVariationSum w G T n -
          ∫ s in Set.Icc 0 T, w s ∂(squareVariationStieltjesMeasure hVG)| < ε := by
    linarith
  simpa [Real.dist_eq] using hfinal

/-- The weighted quadratic partition sum of a scalar path on `[0, T]`
along the `n`-th row of an admissible partition sequence. -/
def weightedPartitionSquareVariationSum
    (f : NNReal → ℝ) (X : NNReal → ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    f (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2

/-- Unfolding
`weightedPartitionSquareVariationSum` exposes the defining weighted sum. -/
@[simp] theorem weightedPartitionSquareVariationSum_def
    (f : NNReal → ℝ) (X : NNReal → ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) :
    weightedPartitionSquareVariationSum f X P T n =
      Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
        f (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2 := rfl

end
