/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation
public import ReasLib.Probability.Process.TimePartition.Step
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pathwise quadratic variation

For a continuous real path with continuous square variation along an admissible
partition sequence, this file chooses the limiting variation path and proves that it
is increasing and starts at zero. The associated Lebesgue–Stieltjes measure gives
each initial interval the mass prescribed by the variation path.

When each squared increment is weighted by a continuous function evaluated at its
left endpoint, the sums converge to the integral of that function against the
variation measure on the given time interval.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

/-- The canonical continuous square-variation path attached to `hX : HasContinuousSquareVariationAlongPartition X P`.
-/
def PathVariation.bracket
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) : ContinuousMap NNReal ℝ :=
  Classical.choose hX

/-- The chosen path `PathVariation.bracket X P hX` is a continuous square-variation witness of `X`
along `P`. -/
theorem PathVariation.bracket_spec
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) :
    HasSquareVariationAlongPartition X P (PathVariation.bracket X P hX) := by
  -- Proof comment: `PathVariation.bracket` is exactly the witness chosen from the owner
  -- property `HasContinuousSquareVariationAlongPartition`.
  simpa [PathVariation.bracket] using Classical.choose_spec hX

/-- The square-variation partition sum on the degenerate interval
`[0, 0]` vanishes. -/
lemma PathVariation.squareSum_zero
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n : ℕ) :
    partitionPVariationSum P 2 X 0 n = 0 := by
  -- Proof comment: at the zero horizon the truncated partition range is empty.
  rw [partitionPVariationSum, TimePartition.boundIndex_zero]
  simp

/-- Every square-variation witness along `P` starts from `0`. -/
lemma HasSquareVariationAlongPartition.zero
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V) :
    V 0 = 0 := by
  have hlimX :
      Tendsto (partitionPVariationSum P 2 X 0) atTop (nhds (V 0)) :=
    HasSquareVariationAlongPartition.tendsto_partition_sum hX 0
  have hlim0 :
      Tendsto (partitionPVariationSum P 2 X 0) atTop (nhds (0 : ℝ)) := by
    have hzeroSeq : partitionPVariationSum P 2 X 0 = fun _ ↦ (0 : ℝ) := by
      funext n
      exact PathVariation.squareSum_zero X P n
    rw [hzeroSeq]
    exact tendsto_const_nhds
  -- Proof comment: the defining square sums at time `0` are identically zero, so the witness
  -- must have the same value at `0`.
  exact tendsto_nhds_unique hlimX hlim0

/-- The monotone full square-sum obtained by discarding the final
clipped increment whenever the next partition point has already crossed the horizon `T`. -/
def partitionSquareVariationFullSum
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    if P n (k + 1) ≤ T then
      (X (P n (k + 1)) - X (P n k)) ^ 2
    else 0

/-- For each fixed partition row, the full square-sum is monotone in
the time horizon. -/
lemma partitionSquareVariationFullSum_monotone
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n : ℕ) :
    Monotone (fun T ↦ partitionSquareVariationFullSum X P T n) := by
  intro S T hST
  let term : NNReal → ℕ → ℝ := fun U k ↦
    if P n (k + 1) ≤ U then
      (X (P n (k + 1)) - X (P n k)) ^ 2
    else 0
  have hterm_nonneg :
      ∀ U k, 0 ≤ term U k := by
    intro U k
    by_cases hk : P n (k + 1) ≤ U
    · simpa [term, hk] using sq_nonneg (X (P n (k + 1)) - X (P n k))
    · simp [term, hk]
  have hsubset :
      Finset.range (partitionBoundIndex P n S) ⊆
        Finset.range (partitionBoundIndex P n T) :=
    Finset.range_subset_range.2 (TimePartition.boundIndex_monotone P n hST)
  calc
    partitionSquareVariationFullSum X P S n
        = Finset.sum (Finset.range (partitionBoundIndex P n S)) (term S) := by
            simp [partitionSquareVariationFullSum, term]
    _ ≤ Finset.sum (Finset.range (partitionBoundIndex P n S)) (term T) := by
      -- Proof comment: on the common initial range, increasing the horizon can only switch a
      -- zero term on to the corresponding square increment.
      refine Finset.sum_le_sum ?_
      intro k hk
      change term S k ≤ term T k
      by_cases hS' : P n (k + 1) ≤ S
      · have hT' : P n (k + 1) ≤ T := hS'.trans hST
        simp [term, hS', hT']
      · rw [show term S k = 0 by simp [term, hS']]
        exact hterm_nonneg T k
    _ ≤ Finset.sum (Finset.range (partitionBoundIndex P n T)) (term T) := by
      -- Proof comment: enlarging the range adds only nonnegative square increments.
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hknot
        exact hterm_nonneg T k)
    _ = partitionSquareVariationFullSum X P T n := by
        simp [partitionSquareVariationFullSum, term]

/-- Replacing the clipped final increment in the square-variation sum
by `0` changes the sum by at most the last boundary square. -/
lemma partitionSquareVariationSum_sub_fullSum_le_boundary
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    0 ≤ partitionPVariationSum P 2 X T n - partitionSquareVariationFullSum X P T n ∧
      partitionPVariationSum P 2 X T n - partitionSquareVariationFullSum X P T n ≤
        (X T - X (partitionPredecessorPoint P n T)) ^ 2 := by
  let core : ℕ → ℝ := fun j ↦ (X (P n (j + 1)) - X (P n j)) ^ 2
  rcases Nat.eq_zero_or_pos (partitionBoundIndex P n T) with hidx | hidx
  · -- Proof comment: if the truncation index is `0`, then `T = 0`, so both sums are empty.
    have hzero : P n 0 = 0 := hP.zero_eq n
    have hT0 : T = 0 := by
      have hle0 : T ≤ P n 0 := by
        simpa [hidx] using le_partitionBoundIndex_time P n T
      have hle0' : T ≤ 0 := by simpa [hzero] using hle0
      exact le_antisymm hle0' bot_le
    subst hT0
    simp [partitionPVariationSum, partitionSquareVariationFullSum, partitionPredecessorPoint,
      TimePartition.boundIndex_zero, hzero]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, partitionBoundIndex P n T = k + 1 :=
      ⟨partitionBoundIndex P n T - 1, (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt : k < partitionBoundIndex P n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hT_le_next : T ≤ P n (k + 1) := by
      simpa [hk] using le_partitionBoundIndex_time P n T
    have hboundary :
        partitionPredecessorPoint P n T = P n k := by
      simp [partitionPredecessorPoint, hk]
    have hboundary_sq :
        (X T - X (P n k)) ^ 2 = (X T - X (partitionPredecessorPoint P n T)) ^ 2 := by
      rw [hboundary]
    have hclipped :
        partitionPVariationSum P 2 X T n =
          Finset.sum (Finset.range k) core +
            (X T - X (partitionPredecessorPoint P n T)) ^ 2 := by
      -- Proof comment: split off the final clipped increment at index `k`; earlier intervals lie
      -- fully inside `[0, T]`.
      rw [partitionPVariationSum, hk, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj_succ_lt : j + 1 < partitionBoundIndex P n T := by
          simpa [hk] using Nat.succ_lt_succ (Finset.mem_range.mp hj)
        have hj_time : P n (j + 1) < T :=
          TimePartition.point_lt_time_of_lt_boundIndex P n (j + 1) T hj_succ_lt
        simp [core, Real.rpow_two, partitionNextPointUpTo, min_eq_left (le_of_lt hj_time),
          sq_abs]
      · simp [Real.rpow_two, partitionNextPointUpTo, min_eq_right hT_le_next, sq_abs,
          hboundary_sq]
    have hfull :
        partitionSquareVariationFullSum X P T n =
          Finset.sum (Finset.range k) core +
            (if P n (k + 1) ≤ T then
              (X (P n (k + 1)) - X (P n k)) ^ 2
            else 0) := by
      -- Proof comment: the full sum has the same initial block, followed by the final
      -- untruncated interval only when its right endpoint is still within the horizon.
      rw [partitionSquareVariationFullSum, hk, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_succ_lt : j + 1 < partitionBoundIndex P n T := by
        simpa [hk] using Nat.succ_lt_succ (Finset.mem_range.mp hj)
      have hj_time : P n (j + 1) < T :=
        TimePartition.point_lt_time_of_lt_boundIndex P n (j + 1) T hj_succ_lt
      rw [ite_eq_left (le_of_lt hj_time)]
    by_cases hlast : P n (k + 1) ≤ T
    · have hlast_eq : P n (k + 1) = T := le_antisymm hlast hT_le_next
      have hlast_sq :
          (X (P n (k + 1)) - X (P n k)) ^ 2 =
            (X T - X (partitionPredecessorPoint P n T)) ^ 2 := by
        rw [hlast_eq, hboundary]
      rw [hclipped, hfull, ite_eq_left hlast, hlast_sq]
      constructor
      · ring_nf
        norm_num
      · ring_nf
        nlinarith [sq_nonneg (X T - X (partitionPredecessorPoint P n T))]
    · rw [hclipped, hfull, ite_eq_right hlast, add_zero]
      constructor
      · ring_nf
        nlinarith [sq_nonneg (X T - X (partitionPredecessorPoint P n T))]
      · ring_nf
        rfl

/-- The full square-sums have the same limit as the clipped
square-variation partition sums. -/
lemma PathVariation.tendsto_fullSum
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V)
    (T : NNReal) :
    Tendsto (partitionSquareVariationFullSum X P T) atTop (nhds (V T)) := by
  have hpoint :
      Tendsto (fun n ↦ partitionPredecessorPoint P n T) atTop (nhds T) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP.mesh_tendsto_zero
      (fun n ↦ bot_le) ?_
    intro n
    simpa [edist_comm] using partitionPredecessorPointWithinMesh P n T
  have hboundary :
      Tendsto
        (fun n ↦ (X T - X (partitionPredecessorPoint P n T)) ^ 2)
        atTop
        (nhds 0) := by
    -- Proof comment: continuity of `X` turns convergence of the boundary point into vanishing of
    -- the omitted terminal increment.
    have hcont : Continuous fun x : NNReal ↦ (X T - X x) ^ 2 :=
      (continuous_const.sub X.continuous).pow 2
    simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp hpoint
  have hdiff :
      Tendsto
        (fun n ↦ partitionPVariationSum P 2 X T n - partitionSquareVariationFullSum X P T n)
        atTop
        (nhds 0) := by
    refine squeeze_zero
      (fun n ↦ (partitionSquareVariationSum_sub_fullSum_le_boundary X P T n).1)
      (fun n ↦ (partitionSquareVariationSum_sub_fullSum_le_boundary X P T n).2)
      hboundary
  have hsum :
      Tendsto (partitionPVariationSum P 2 X T) atTop (nhds (V T)) :=
    HasSquareVariationAlongPartition.tendsto_partition_sum hX T
  -- Proof comment: subtract the vanishing boundary error from the clipped partition sums.
  simpa [sub_eq_add_neg, sub_sub_cancel] using hsum.sub hdiff

/-- The canonical bracket `PathVariation.bracket X P hX` starts at `0` and is monotone, so it
determines its canonical Stieltjes measure. -/
theorem PathVariation.bracket_zero_and_monotone
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) :
    PathVariation.bracket X P hX 0 = 0 ∧ Monotone (PathVariation.bracket X P hX) := by
  have hspec := PathVariation.bracket_spec X P hX
  refine ⟨HasSquareVariationAlongPartition.zero X P hspec, ?_⟩
  intro s t hst
  -- Proof comment: compare the monotone full partition sums at the horizons `s` and `t`, then
  -- pass to the limit along the chosen square-variation witness.
  exact
    le_of_tendsto_of_tendsto'
      (PathVariation.tendsto_fullSum X P hspec s)
      (PathVariation.tendsto_fullSum X P hspec t)
      (fun n ↦ partitionSquareVariationFullSum_monotone X P n hst)

/-- The canonical Stieltjes measure `d⟨X⟩` attached to the chosen bracket witness
`PathVariation.bracket X P hX`. -/
def PathVariation.bracketMeasure
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) : Measure NNReal :=
  (((PathVariation.bracket_zero_and_monotone X P hX).2).stieltjesFunction).measure

/-- The canonical bracket measure has finite mass on each interval
`Set.Icc 0 T`. -/
lemma PathVariation.bracketMeasure_Icc_ne_top
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) (T : NNReal) :
    PathVariation.bracketMeasure X P hX (Set.Icc 0 T) ≠ ⊤ := by
  obtain ⟨hzero, hmono⟩ := PathVariation.bracket_zero_and_monotone X P hX
  have hright :
      Function.rightLim (PathVariation.bracket X P hX) T = PathVariation.bracket X P hX T := by
    exact ((PathVariation.bracket X P hX).continuous.continuousAt.continuousWithinAt).rightLim_eq
  have hleft :
      Function.leftLim (hmono.stieltjesFunction) 0 = 0 := by
    have hleft_eval :
        Function.leftLim (hmono.stieltjesFunction) 0 = hmono.stieltjesFunction 0 :=
      leftLim_eq_of_isBot isBot_bot
    have hright0 :
        Function.rightLim (PathVariation.bracket X P hX) 0 = 0 := by
      simpa [hzero] using
        ((PathVariation.bracket X P hX).continuous.continuousAt.continuousWithinAt.rightLim_eq
          (a := (0 : NNReal)))
    have hzero_eval : hmono.stieltjesFunction 0 = 0 := by
      rw [Monotone.stieltjesFunction_eq]
      exact hright0
    exact hleft_eval.trans hzero_eval
  have hnonneg : 0 ≤ PathVariation.bracket X P hX T := by
    rw [← hzero]
    exact hmono bot_le
  -- Proof comment: `measure_Icc` computes the interval mass explicitly as an `ENNReal.ofReal`
  -- value, hence that mass is finite.
  rw [PathVariation.bracketMeasure, StieltjesFunction.measure_Icc]
  simp [Monotone.stieltjesFunction_eq, hright, hleft, hnonneg]

/-- The canonical bracket measure realizes the chosen bracket path on
intervals `Set.Icc 0 T`. -/
lemma PathVariation.bracketMeasure_realizes
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) :
    ∀ T : NNReal,
      PathVariation.bracket X P hX T =
        ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂(PathVariation.bracketMeasure X P hX) := by
  obtain ⟨hzero, hmono⟩ := PathVariation.bracket_zero_and_monotone X P hX
  intro T
  have hright :
      Function.rightLim (PathVariation.bracket X P hX) T = PathVariation.bracket X P hX T := by
    -- Proof comment: continuity removes the right-limit correction in the Stieltjes function.
    exact ((PathVariation.bracket X P hX).continuous.continuousAt.continuousWithinAt).rightLim_eq
  have hleft :
      Function.leftLim (hmono.stieltjesFunction) 0 = 0 := by
    -- Proof comment: continuity at the left endpoint identifies the Stieltjes left limit with
    -- the initial value `0`.
    have hleft_eval :
        Function.leftLim (hmono.stieltjesFunction) 0 = hmono.stieltjesFunction 0 :=
      leftLim_eq_of_isBot isBot_bot
    have hright0 :
        Function.rightLim (PathVariation.bracket X P hX) 0 = 0 := by
      simpa [hzero] using
        ((PathVariation.bracket X P hX).continuous.continuousAt.continuousWithinAt.rightLim_eq
          (a := (0 : NNReal)))
    have hzero_eval : hmono.stieltjesFunction 0 = 0 := by
      rw [Monotone.stieltjesFunction_eq]
      exact hright0
    exact hleft_eval.trans hzero_eval
  have hnonneg : 0 ≤ PathVariation.bracket X P hX T := by
    -- Proof comment: monotonicity and the normalization at `0` force the bracket to stay
    -- nonnegative on `[0, ∞)`.
    rw [← hzero]
    exact hmono bot_le
  have hmass :
      (PathVariation.bracketMeasure X P hX).real (Set.Icc 0 T) =
        PathVariation.bracket X P hX T := by
    -- Proof comment: `measure_Icc` computes the interval mass by the endpoint increment of the
    -- associated Stieltjes function.
    rw [Measure.real_def, PathVariation.bracketMeasure, StieltjesFunction.measure_Icc]
    simp [Monotone.stieltjesFunction_eq, hright, hleft, hnonneg]
  simpa using hmass.symm

/-- The weighted quadratic partition sum of a path on `[0,T]`
along the `n`-th row of an admissible partition sequence. -/
def weightedPartitionQuadraticVariationApproximationUpTo
    (f : NNReal → ℝ) (X : NNReal → ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    f (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2

/-- Unfolding
`weightedPartitionQuadraticVariationApproximationUpTo` exposes the defining weighted sum. -/
@[simp] theorem weightedPartitionQuadraticVariationApproximationUpTo_def
    (f : NNReal → ℝ) (X : NNReal → ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo f X P T n =
      Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
        f (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2 := by
  -- Unfold the local weighted-sum definition.
  rfl

/-- Constant weight `1` rewrites the weighted quadratic sum as the
square-variation partition sum. -/
lemma PathVariation.weightedSum_one
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n =
      partitionPVariationSum P 2 X T n := by
  -- Normalize both sides to the same finite sum of squared increments.
  rw [weightedPartitionQuadraticVariationApproximationUpTo_def, partitionPVariationSum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  -- Replace `|ΔX| ^ 2` by the ordinary square `ΔX ^ 2`.
  simp [Real.rpow_two, sq_abs]

/-- The representing measure identifies the interval mass on
`Set.Icc 0 T` with the chosen square-variation value `V T`. -/
private lemma PathVariation.real_Icc_of_represents
    {V : NNReal → ℝ} (μV : Measure NNReal)
    (hμV :
      ∀ T : NNReal,
        V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μV)
    (T : NNReal) :
    μV.real (Set.Icc 0 T) = V T := by
  -- Rewrite the set integral of the constant function `1` as the interval mass of `μV`.
  simpa using (hμV T).symm

/-- The representing measure identifies the real mass of
`Set.Ioc a b` with the increment `V b - V a`. -/
lemma PathVariation.real_Ioc_eq_sub
    {V : NNReal → ℝ} (μV : Measure NNReal)
    (hμV :
      ∀ T : NNReal,
        V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μV)
    {a b : NNReal} (ha : 0 ≤ a) (hab : a ≤ b)
    (hfin : μV (Set.Icc 0 b) ≠ ⊤) :
    μV.real (Set.Ioc a b) = V b - V a := by
  have hunion : Set.Icc 0 b = Set.Icc 0 a ∪ Set.Ioc a b := by
    ext x
    constructor
    · intro hx
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨lt_of_not_ge hxa, hx.2⟩
    · intro hx
      rcases hx with hx | hx
      · exact ⟨hx.1, le_trans hx.2 hab⟩
      · exact ⟨le_trans ha (le_of_lt hx.1), hx.2⟩
  have hdisj : Disjoint (Set.Icc 0 a) (Set.Ioc a b) := by
    rw [Set.disjoint_left]
    intro x hxIcc hxIoc
    exact (not_lt_of_ge hxIcc.2) hxIoc.1
  have hmass :
      μV.real (Set.Icc 0 b) =
        μV.real (Set.Icc 0 a) + μV.real (Set.Ioc a b) := by
    have hmassUnion :
        μV.real (Set.Icc 0 a ∪ Set.Ioc a b) =
          μV.real (Set.Icc 0 a) + μV.real (Set.Ioc a b) := by
      simpa using
        (measureReal_union₀
          measurableSet_Ioc.nullMeasurableSet hdisj.aedisjoint
          (measure_ne_top_of_subset (by
            intro x hx
            exact ⟨hx.1, le_trans hx.2 hab⟩) hfin)
          (measure_ne_top_of_subset (by
            intro x hx
            exact ⟨le_trans ha (le_of_lt hx.1), hx.2⟩) hfin))
    simpa [hunion] using hmassUnion
  linarith [hmass, PathVariation.real_Icc_of_represents μV hμV a,
    PathVariation.real_Icc_of_represents μV hμV b]

/-- Integrating a constant weight over `Set.Icc 0 T` against the
representing measure multiplies that constant by the square-variation value `V T`. -/
private lemma PathVariation.integral_const_of_represents
    {V : NNReal → ℝ} (μV : Measure NNReal)
    (hμV :
      ∀ T : NNReal,
        V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μV)
    (T : NNReal) (c : ℝ) :
    ∫ _ in Set.Icc 0 T, c ∂μV = c * V T := by
  -- Reduce the constant integral to the interval mass and rewrite that mass as `V T`.
  rw [MeasureTheory.integral_const, smul_eq_mul]
  calc
    (μV.restrict (Set.Icc 0 T)).real Set.univ * c = μV.real (Set.Icc 0 T) * c := by simp
    _ = V T * c := by rw [PathVariation.real_Icc_of_represents μV hμV T]
    _ = c * V T := by ring

/-- Integrating the prefix indicator `Set.Icc 0 τ` over `Set.Icc 0 T`
recovers the square-variation value `V τ` when `τ ≤ T`. -/
private lemma PathVariation.integral_prefix_of_represents
    {V : NNReal → ℝ} (μV : Measure NNReal)
    (hμV :
      ∀ T : NNReal,
        V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μV)
    {τ T : NNReal} (hτT : τ ≤ T) :
    ∫ s in Set.Icc 0 T,
        Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s ∂μV =
      V τ := by
  have hinter :
      Set.Icc (0 : NNReal) T ∩ Set.Icc (0 : NNReal) τ = Set.Icc (0 : NNReal) τ := by
    ext s
    constructor
    · intro hs
      exact hs.2
    · intro hs
      exact ⟨⟨hs.1, le_trans hs.2 hτT⟩, hs⟩
  have hsubset : Set.Icc (0 : NNReal) τ ⊆ Set.Icc (0 : NNReal) T := by
    intro s hs
    exact ⟨hs.1, le_trans hs.2 hτT⟩
  have hinter' :
      Set.Icc (0 : NNReal) τ ∩ Set.Icc (0 : NNReal) T = Set.Icc (0 : NNReal) τ := by
    rw [Set.inter_comm, hinter]
  -- Proof comment: collapse the outer restriction with the inner prefix indicator.
  calc
    ∫ s in Set.Icc 0 T, Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s ∂μV
        = ∫ s, Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s
            ∂(μV.restrict (Set.Icc 0 T)) := by
          rfl
    _ = ∫ s in Set.Icc 0 τ, (1 : ℝ) ∂(μV.restrict (Set.Icc 0 T)) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ s in Set.Icc 0 τ, (1 : ℝ) ∂μV := by
          simp [Measure.restrict_restrict, hinter']
    _ = V τ := by
          simpa using (hμV τ).symm

/-- The unweighted quadratic sums are nonnegative term by term. -/
lemma PathVariation.weightedSum_one_nonneg
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    0 ≤ weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n := by
  -- Each summand is a square, so the whole finite sum stays nonnegative.
  rw [weightedPartitionQuadraticVariationApproximationUpTo_def]
  refine Finset.sum_nonneg ?_
  intro k hk
  simpa using sq_nonneg (X (partitionNextPointUpTo P n k T) - X (P n k))

/-- Specializing the weight to `1` recovers the convergence already
packaged in `HasSquareVariationAlongPartition`. -/
lemma tendsto_weightedPartitionQuadraticVariationApproximationUpTo_one
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V)
    (T : NNReal) :
    Tendsto
      (fun n : ℕ ↦ weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n)
      atTop
      (nhds (V T)) := by
  -- Rewrite the constant-weight sums to the defining square-variation partition sums.
  convert HasSquareVariationAlongPartition.tendsto_partition_sum hX T using 1
  ext n
  exact PathVariation.weightedSum_one X P T n

/-- The constant-weight quadratic masses are eventually bounded by
`|V T| + 1` once they converge to `V T`. -/
private lemma PathVariation.eventually_weightedSum_one_le
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V)
    (T : NNReal) :
    ∀ᶠ n in atTop,
      weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n ≤
        |V T| + 1 := by
  -- Convergence to `V T` eventually traps the nonnegative masses inside the radius-`1` ball.
  have hconst :
      Tendsto
        (fun n : ℕ ↦
          weightedPartitionQuadraticVariationApproximationUpTo
            (fun _ ↦ (1 : ℝ)) X P T n)
        atTop
        (nhds (V T)) :=
    tendsto_weightedPartitionQuadraticVariationApproximationUpTo_one X P hX T
  filter_upwards [hconst (Metric.ball_mem_nhds _ zero_lt_one)] with n hn
  have hball :
      V T <
          1 + weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n ∧
        weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n - V T < 1 := by
    simpa [Metric.ball, Real.dist_eq, abs_lt] using hn
  have hupper :
      weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n < V T + 1 := by
    linarith
  have hV_abs : V T + 1 ≤ |V T| + 1 := by
    gcongr
    exact le_abs_self (V T)
  exact le_of_lt (lt_of_lt_of_le hupper hV_abs)

/-- A uniform error bound on `[0,T]` controls the difference of the
corresponding weighted quadratic sums by the unweighted quadratic mass. -/
lemma PathVariation.abs_weightedSum_sub_le
    (g h : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) (ε : ℝ)
    (hε : ∀ s ∈ Set.Icc 0 T, |g s - h s| ≤ ε)
    (n : ℕ) :
    |weightedPartitionQuadraticVariationApproximationUpTo g X P T n -
        weightedPartitionQuadraticVariationApproximationUpTo h X P T n| ≤
      ε * weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n := by
  have hrewrite :
      weightedPartitionQuadraticVariationApproximationUpTo g X P T n -
          weightedPartitionQuadraticVariationApproximationUpTo h X P T n =
        Finset.sum (Finset.range (partitionBoundIndex P n T))
          (fun k ↦
            (g (P n k) - h (P n k)) *
              (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2) := by
    -- Rewrite the difference of weighted sums into one sum with coefficient `g - h`.
    rw [weightedPartitionQuadraticVariationApproximationUpTo_def,
      weightedPartitionQuadraticVariationApproximationUpTo_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    ring
  calc
    |weightedPartitionQuadraticVariationApproximationUpTo g X P T n -
        weightedPartitionQuadraticVariationApproximationUpTo h X P T n|
        = |Finset.sum (Finset.range (partitionBoundIndex P n T))
            (fun k ↦
              (g (P n k) - h (P n k)) *
                (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2)| := by
            rw [hrewrite]
    _ ≤ Finset.sum (Finset.range (partitionBoundIndex P n T))
          (fun k ↦
            |(g (P n k) - h (P n k)) *
              (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2|) := by
      exact
        Finset.abs_sum_le_sum_abs
          (fun k ↦
            (g (P n k) - h (P n k)) *
              (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2)
          (Finset.range (partitionBoundIndex P n T))
    _ = Finset.sum (Finset.range (partitionBoundIndex P n T))
          (fun k ↦
            |g (P n k) - h (P n k)| *
              (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hsquare_nonneg :
          0 ≤ (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2 := by
        exact sq_nonneg (X (partitionNextPointUpTo P n k T) - X (P n k))
      rw [abs_mul, abs_of_nonneg hsquare_nonneg]
    _ ≤ Finset.sum (Finset.range (partitionBoundIndex P n T))
          (fun k ↦ ε * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have hk' : k < partitionBoundIndex P n T := by
        exact Finset.mem_range.mp hk
      have hk_mem : P n k ∈ Set.Icc 0 T :=
        TimePartition.point_mem_Icc_of_lt_boundIndex P n k T hk'
      have hpoint : |g (P n k) - h (P n k)| ≤ ε :=
        hε _ hk_mem
      have hsquare_nonneg :
          0 ≤ (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2 := by
        exact sq_nonneg (X (partitionNextPointUpTo P n k T) - X (P n k))
      have habs :
          |(g (P n k) - h (P n k)) *
              (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2|
            = |g (P n k) - h (P n k)| *
                (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hsquare_nonneg]
      -- Normalize the absolute value of the product before applying the coefficient bound.
      simpa [habs] using mul_le_mul_of_nonneg_right hpoint hsquare_nonneg
    _ = ε * weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n := by
      -- Factor out the constant coefficient `ε` and recover the constant-weight quadratic mass.
      rw [weightedPartitionQuadraticVariationApproximationUpTo_def, Finset.mul_sum]
      simp only [one_mul]

/-- The weighted quadratic partition sum is additive in the weight.
-/
lemma PathVariation.weightedSum_add
    (g h : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo (fun s ↦ g s + h s) X P T n =
      weightedPartitionQuadraticVariationApproximationUpTo g X P T n +
        weightedPartitionQuadraticVariationApproximationUpTo h X P T n := by
  -- Proof comment: expand the defining sum and distribute the coefficient over each square.
  rw [weightedPartitionQuadraticVariationApproximationUpTo_def,
    weightedPartitionQuadraticVariationApproximationUpTo_def,
    weightedPartitionQuadraticVariationApproximationUpTo_def]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]

/-- Scaling the weight scales the weighted quadratic partition sum.
-/
lemma PathVariation.weightedSum_const_mul
    (c : ℝ) (g : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo (fun s ↦ c * g s) X P T n =
      c * weightedPartitionQuadraticVariationApproximationUpTo g X P T n := by
  -- Proof comment: factor the scalar `c` out of the defining finite sum.
  rw [weightedPartitionQuadraticVariationApproximationUpTo_def,
    weightedPartitionQuadraticVariationApproximationUpTo_def, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  ring

/-- A constant weight is the constant multiple of the unweighted
quadratic mass. -/
lemma PathVariation.weightedSum_const
    (c : ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ c) X P T n =
      c * weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n := by
  -- Proof comment: this is the scaling lemma specialized to the constant function `1`.
  simpa using
    PathVariation.weightedSum_const_mul
      c (fun _ ↦ (1 : ℝ)) X P T n

/-- The weighted quadratic partition sum commutes with a finite sum
of weights. -/
lemma PathVariation.weightedSum_finset_sum
    {ι : Type*} (s : Finset ι) (w : ι → NNReal → ℝ)
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    weightedPartitionQuadraticVariationApproximationUpTo
        (fun t ↦ Finset.sum s fun i ↦ w i t) X P T n =
      Finset.sum s fun i ↦ weightedPartitionQuadraticVariationApproximationUpTo (w i) X P T n := by
  -- Proof comment: expand the outer weighted sum, distribute the inner finite sum over each square,
  -- and commute the two finite summations.
  simp_rw [weightedPartitionQuadraticVariationApproximationUpTo_def]
  calc
    Finset.sum (Finset.range (partitionBoundIndex P n T)) (fun k ↦
        (Finset.sum s fun i ↦ w i (P n k)) *
          (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2)
        =
          Finset.sum (Finset.range (partitionBoundIndex P n T)) (fun k ↦
            Finset.sum s fun i ↦
              w i (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            rw [Finset.sum_mul]
    _ =
          Finset.sum s fun i ↦
            Finset.sum (Finset.range (partitionBoundIndex P n T)) (fun k ↦
              w i (P n k) * (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2) := by
            rw [Finset.sum_comm]
    _ =
          Finset.sum s fun i ↦
            weightedPartitionQuadraticVariationApproximationUpTo (w i) X P T n := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [weightedPartitionQuadraticVariationApproximationUpTo_def]

/-- If the indicator weight is the prefix
`Set.indicator (Set.Icc 0 (P n j)) (fun _ ↦ 1)`, then the weighted quadratic sum up to `T` splits
into the constant-weight sum up to `P n j` plus the single boundary increment that starts at
`P n j`. -/
private lemma PathVariation.weightedSum_prefix_eq
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n j : ℕ) (T : NNReal) (hjT : P n j < T) :
    weightedPartitionQuadraticVariationApproximationUpTo
        (Set.indicator (Set.Icc 0 (P n j)) (fun _ ↦ (1 : ℝ))) X P T n =
      weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P (P n j) n +
        (X (partitionNextPointUpTo P n j T) - X (P n j)) ^ 2 := by
  let term : ℕ → ℝ := fun k ↦
    Set.indicator (Set.Icc 0 (P n j)) (fun _ ↦ (1 : ℝ)) (P n k) *
      (X (partitionNextPointUpTo P n k T) - X (P n k)) ^ 2
  have hjBound : j < partitionBoundIndex P n T :=
    lt_partitionBoundIndex_of_partitionPoint_lt_time P n j T hjT
  have hboundEq : partitionBoundIndex P n (P n j) = j :=
    partitionBoundIndex_eq_of_partitionPoint P n j
  have htruncate :
      weightedPartitionQuadraticVariationApproximationUpTo
          (Set.indicator (Set.Icc 0 (P n j)) (fun _ ↦ (1 : ℝ))) X P T n =
        Finset.sum (Finset.range (j + 1)) term := by
    rw [weightedPartitionQuadraticVariationApproximationUpTo_def]
    have hsplit :
        Finset.sum (Finset.range (partitionBoundIndex P n T)) term =
          Finset.sum (Finset.range (j + 1)) term +
            Finset.sum (Finset.Ico (j + 1) (partitionBoundIndex P n T)) term := by
      symm
      exact Finset.sum_range_add_sum_Ico term (Nat.succ_le_of_lt hjBound)
    have htail :
        Finset.sum (Finset.Ico (j + 1) (partitionBoundIndex P n T)) term = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hjk : j < k := by
        exact lt_of_lt_of_le (Nat.lt_succ_self j) (Finset.mem_Ico.mp hk).1
      have hnotmem : P n k ∉ Set.Icc 0 (P n j) := by
        have hlt : P n j < P n k :=
          (hP.strictMono n) hjk
        simp [Set.mem_Icc, not_le_of_gt hlt]
      -- Proof comment: once the left endpoint lies strictly beyond `P n j`, the indicator
      -- coefficient vanishes.
      simp [term, hnotmem]
    rw [hsplit, htail, add_zero]
  have hprefix :
      Finset.sum (Finset.range j) term =
        weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P (P n j) n := by
    rw [weightedPartitionQuadraticVariationApproximationUpTo_def, hboundEq]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hklt : k < j := Finset.mem_range.mp hk
    have hk_mem : P n k ∈ Set.Icc 0 (P n j) := by
      constructor
      · exact bot_le
      · exact
          (hP.strictMono n).monotone
            (Nat.le_of_lt hklt)
    have hk1_le : k + 1 ≤ j := Nat.succ_le_of_lt hklt
    have hk1_le_endpoint :
        P n (k + 1) ≤ P n j :=
      (hP.strictMono n).monotone hk1_le
    have hk1_le_time : P n (k + 1) ≤ T := le_trans hk1_le_endpoint (le_of_lt hjT)
    -- Proof comment: before the coarse endpoint `P n j`, both truncations use the same successor.
    simp [term, hk_mem, partitionNextPointUpTo, min_eq_left hk1_le_endpoint,
      min_eq_left hk1_le_time]
  have hj_mem : P n j ∈ Set.Icc 0 (P n j) := by
    constructor
    · exact bot_le
    · exact le_rfl
  -- Proof comment: split off the unique nonzero boundary term at the endpoint `P n j`.
  calc
    weightedPartitionQuadraticVariationApproximationUpTo
        (Set.indicator (Set.Icc 0 (P n j)) (fun _ ↦ (1 : ℝ))) X P T n
        = Finset.sum (Finset.range (j + 1)) term := htruncate
    _ = Finset.sum (Finset.range j) term + term j := by
          rw [Finset.sum_range_succ]
    _ = weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P (P n j) n +
          (X (partitionNextPointUpTo P n j T) - X (P n j)) ^ 2 := by
          rw [hprefix]
          simp [term, hj_mem]

/-- After reindexing a coarse endpoint into a finer row, the
`Set.Icc`-indicator weighted sum splits into the endpoint value and one boundary increment. -/
private lemma PathVariation.weightedSum_coarsePrefix_eq
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (m i n : ℕ) (T : NNReal) (hmn : m ≤ n) (hiT : P m i < T) :
    weightedPartitionQuadraticVariationApproximationUpTo
        (Set.indicator (Set.Icc 0 (P m i)) (fun _ ↦ (1 : ℝ))) X P T n =
      weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P (P m i) n +
        (X (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) -
            X (P m i)) ^ 2 := by
  let j := TimePartition.refinementIndex P m i n
  have hjEq : P n j = P m i :=
    TimePartition.refinementIndex_spec P m i n hmn
  have hjT : P n j < T := by
    simpa [j, hjEq] using hiT
  -- Proof comment: rewrite the coarse endpoint through its refined-row index and use the single
  -- partition-point decomposition.
  simpa [j, hjEq] using
    PathVariation.weightedSum_prefix_eq
      X P n j T hjT

/-- The clipped successor of a coarse endpoint converges back to that
endpoint, so the corresponding boundary square vanishes. -/
private lemma PathVariation.tendsto_boundarySq_zero
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (m i : ℕ) (T : NNReal) (hiT : P m i < T) :
    Tendsto
      (fun n : ℕ ↦
        (X (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) -
            X (P m i)) ^ 2)
      atTop
      (nhds 0) := by
  let q : ℕ → NNReal := fun n ↦
    if hmn : m ≤ n then
      partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T
    else
      P m i
  have hq :
      Tendsto q atTop (nhds (P m i)) := by
    rw [tendsto_iff_edist_tendsto_0]
    -- Proof comment: after row `m`, every clipped successor stays within one mesh width of the
    -- coarse endpoint, and the mesh tends to `0`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hP.mesh_tendsto_zero
      (fun n ↦ bot_le) ?_
    intro n
    by_cases hmn : m ≤ n
    · simpa [q, hmn, edist_comm] using
        TimePartition.edist_refinementNext_le_mesh P m i n T hmn hiT
    · simp [q, hmn]
  have hXq :
      Tendsto (fun n : ℕ ↦ X (q n)) atTop (nhds (X (P m i))) :=
    ((X.continuousAt (P m i)).tendsto.comp hq)
  have hdiff :
      Tendsto (fun n : ℕ ↦ X (q n) - X (P m i)) atTop (nhds 0) := by
    -- Proof comment: continuity of the path turns the endpoint convergence into vanishing
    -- boundary increments.
    have hconstX :
        Tendsto (fun _ : ℕ ↦ X (P m i)) atTop (nhds (X (P m i))) :=
      tendsto_const_nhds
    simpa using hXq.sub hconstX
  have hsq :
      Tendsto (fun n : ℕ ↦ (X (q n) - X (P m i)) ^ 2) atTop (nhds 0) := by
    -- Proof comment: squaring preserves the convergence of the boundary increment to `0`.
    simpa [pow_two] using hdiff.mul hdiff
  have hevent :
      (fun n : ℕ ↦ (X (q n) - X (P m i)) ^ 2) =ᶠ[atTop]
        (fun n : ℕ ↦
          (X (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) -
              X (P m i)) ^ 2) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    simp [q, hmn]
  exact Tendsto.congr' hevent hsq

/-- The weighted sum for a single prefix indicator converges to the
matching endpoint value of the square-variation path. -/
private lemma PathVariation.tendsto_weightedSum_prefix
    (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V)
    (m i : ℕ) (T : NNReal) (hiT : P m i < T) :
    Tendsto
      (fun n : ℕ ↦
        weightedPartitionQuadraticVariationApproximationUpTo
          (Set.indicator (Set.Icc 0 (P m i)) (fun _ ↦ (1 : ℝ))) X P T n)
      atTop
      (nhds (V (P m i))) := by
  have hendpoint :
      Tendsto
        (fun n : ℕ ↦
          weightedPartitionQuadraticVariationApproximationUpTo
            (fun _ ↦ (1 : ℝ)) X P (P m i) n)
        atTop
        (nhds (V (P m i))) :=
    tendsto_weightedPartitionQuadraticVariationApproximationUpTo_one X P hX (P m i)
  have hboundary :
      Tendsto
        (fun n : ℕ ↦
          (X (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) -
              X (P m i)) ^ 2)
        atTop
        (nhds 0) :=
    PathVariation.tendsto_boundarySq_zero X P m i T hiT
  have hsplit :
      (fun n : ℕ ↦
        weightedPartitionQuadraticVariationApproximationUpTo
          (fun _ ↦ (1 : ℝ)) X P (P m i) n +
            (X (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) -
                X (P m i)) ^ 2) =ᶠ[atTop]
        (fun n : ℕ ↦
          weightedPartitionQuadraticVariationApproximationUpTo
            (Set.indicator (Set.Icc 0 (P m i)) (fun _ ↦ (1 : ℝ))) X P T n) := by
    filter_upwards [eventually_ge_atTop m] with n hmn
    symm
    exact
      PathVariation.weightedSum_coarsePrefix_eq
        X P m i n T hmn hiT
  -- Proof comment: the indicator weight is the endpoint constant-weight sum plus one boundary
  -- square, and that boundary square tends to `0`.
  simpa using Tendsto.congr' hsplit (hendpoint.add hboundary)

/-- The coarse `Set.Icc`-staircase weight has the expected limit as a
finite linear combination of endpoint square-variation values. -/
private lemma PathVariation.tendsto_weightedSum_step
    (f : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    {V : NNReal → ℝ} (hX : HasSquareVariationAlongPartition X P V)
    (m : ℕ) (T : NNReal) :
    Tendsto
      (fun n : ℕ ↦
        weightedPartitionQuadraticVariationApproximationUpTo
          (coarseIccStep f P m T) X P T n)
      atTop
      (nhds
        (f (P m (partitionBoundIndex P m T - 1)) * V T +
          Finset.sum (Finset.range (partitionBoundIndex P m T - 1)) fun i ↦
            (f (P m i) - f (P m (i + 1))) * V (P m (i + 1)))) := by
  let N := partitionBoundIndex P m T
  let cLast : ℝ := f (P m (N - 1))
  let coeff : ℕ → ℝ := fun i ↦ f (P m i) - f (P m (i + 1))
  let indicatorWeight : ℕ → NNReal → ℝ := fun i s ↦
    coeff i * Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ)) s
  have hconst :
      Tendsto
        (fun n : ℕ ↦
          cLast *
            weightedPartitionQuadraticVariationApproximationUpTo
              (fun _ ↦ (1 : ℝ)) X P T n)
        atTop
        (nhds (cLast * V T)) := by
    -- Proof comment: the constant part of the staircase uses the already-known constant-weight
    -- convergence.
    simpa [cLast] using
      tendsto_const_nhds.mul
        (tendsto_weightedPartitionQuadraticVariationApproximationUpTo_one X P hX T)
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              weightedPartitionQuadraticVariationApproximationUpTo
                (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) X P T n)
        atTop
        (nhds
          (Finset.sum (Finset.range (N - 1)) fun i ↦ coeff i * V (P m (i + 1)))) := by
    -- Proof comment: every prefix-indicator term converges to the matching endpoint value, and a
    -- finite sum preserves convergence.
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    have hi_succ_lt : i + 1 < (N - 1) + 1 := Nat.succ_lt_succ hi_lt
    have hN : 0 < N := by
      exact lt_of_lt_of_le (Nat.zero_lt_succ i) (le_trans (Nat.succ_le_of_lt hi_lt) (Nat.sub_le _ _))
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    have hi' : i + 1 < N := by
      simpa [hN_eq] using hi_succ_lt
    have hiT : P m (i + 1) < T :=
      TimePartition.point_lt_time_of_lt_boundIndex P m (i + 1) T hi'
    simpa [coeff] using
      tendsto_const_nhds.mul
        (PathVariation.tendsto_weightedSum_prefix
          X P hX m (i + 1) T hiT)
  have hsumRewrite :
      ∀ n : ℕ,
        weightedPartitionQuadraticVariationApproximationUpTo
            (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) X P T n =
          Finset.sum (Finset.range (N - 1)) fun i ↦
            weightedPartitionQuadraticVariationApproximationUpTo (indicatorWeight i) X P T n := by
    intro n
    -- Proof comment: the weighted partition sum is linear in finite sums of weights.
    rw [PathVariation.weightedSum_finset_sum]
  have hcoeffRewrite :
      ∀ n : ℕ,
        (Finset.sum (Finset.range (N - 1)) fun i ↦
            weightedPartitionQuadraticVariationApproximationUpTo (indicatorWeight i) X P T n) =
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              weightedPartitionQuadraticVariationApproximationUpTo
                (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) X P T n := by
    intro n
    -- Proof comment: factor the scalar coefficient out of each indicator summand.
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [PathVariation.weightedSum_const_mul]
  -- Proof comment: rewrite the staircase weight into its constant part plus the finite indicator
  -- family, then combine the two convergence statements above.
  convert hconst.add hsum using 1
  ext n
  calc
    weightedPartitionQuadraticVariationApproximationUpTo
        (coarseIccStep f P m T) X P T n
        =
          weightedPartitionQuadraticVariationApproximationUpTo
              (fun _ ↦ cLast) X P T n +
            weightedPartitionQuadraticVariationApproximationUpTo
              (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) X P T n := by
          change
            weightedPartitionQuadraticVariationApproximationUpTo
                (fun s ↦ (fun _ ↦ cLast) s +
                  Finset.sum (Finset.range (N - 1)) (fun i ↦ indicatorWeight i s)) X P T n =
              weightedPartitionQuadraticVariationApproximationUpTo
                  (fun _ ↦ cLast) X P T n +
                weightedPartitionQuadraticVariationApproximationUpTo
                  (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) X P T n
          simpa [coarseIccStep, N, cLast, coeff, indicatorWeight] using
            PathVariation.weightedSum_add
              (fun _ ↦ cLast)
              (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s)
              X P T n
    _ =
          cLast *
              weightedPartitionQuadraticVariationApproximationUpTo
                (fun _ ↦ (1 : ℝ)) X P T n +
            weightedPartitionQuadraticVariationApproximationUpTo
              (fun s ↦ Finset.sum (Finset.range (N - 1)) fun i ↦ indicatorWeight i s) X P T n := by
          rw [PathVariation.weightedSum_const]
    _ =
          cLast *
              weightedPartitionQuadraticVariationApproximationUpTo
                (fun _ ↦ (1 : ℝ)) X P T n +
            Finset.sum (Finset.range (N - 1)) fun i ↦
              weightedPartitionQuadraticVariationApproximationUpTo (indicatorWeight i) X P T n := by
          rw [hsumRewrite n]
    _ =
          cLast *
              weightedPartitionQuadraticVariationApproximationUpTo
                (fun _ ↦ (1 : ℝ)) X P T n +
            Finset.sum (Finset.range (N - 1)) fun i ↦
              coeff i *
                weightedPartitionQuadraticVariationApproximationUpTo
                  (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ ↦ (1 : ℝ))) X P T n := by
          rw [hcoeffRewrite n]

/-- The coarse `Set.Icc`-staircase is integrable on `[0,T]` against
the canonical bracket measure. -/
private lemma PathVariation.integrableOn_step
    (f : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P)
    (m : ℕ) (T : NNReal) :
    IntegrableOn (coarseIccStep f P m T) (Set.Icc 0 T) (PathVariation.bracketMeasure X P hX) := by
  let μ := PathVariation.bracketMeasure X P hX
  let ν : Measure NNReal := μ.restrict (Set.Icc 0 T)
  let N := partitionBoundIndex P m T
  let cLast : ℝ := f (P m (N - 1))
  let coeff : ℕ → ℝ := fun i ↦ f (P m i) - f (P m (i + 1))
  have hfinite : μ (Set.Icc 0 T) ≠ ⊤ := PathVariation.bracketMeasure_Icc_ne_top X P hX T
  have hconst :
      Integrable (fun _ : NNReal ↦ cLast) ν := by
    exact integrableOn_const hfinite
  have hindicator :
      ∀ i : ℕ,
        Integrable
          (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ))) ν := by
    intro i
    exact (integrableOn_const (C := (1 : ℝ)) hfinite).indicator measurableSet_Icc
  have hsum :
      Integrable
        (fun s : NNReal ↦
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s) ν := by
    exact
      integrable_finsetSum (Finset.range (N - 1)) fun i hi ↦
        (hindicator i).const_mul (coeff i)
  -- Proof comment: the staircase is a constant plus a finite sum of bounded indicator terms, so
  -- integrability follows termwise.
  change
    Integrable
      (fun s : NNReal ↦
        (fun _ : NNReal ↦ cLast) s +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s) ν
  exact hconst.add hsum

/-- Integrating the coarse `Set.Icc`-staircase against the canonical
bracket measure produces the same finite linear combination as on the partition-sum side. -/
private lemma PathVariation.integral_step_eq
    (f : NNReal → ℝ) (X : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P)
    (m : ℕ) (T : NNReal) :
    ∫ s in Set.Icc 0 T, coarseIccStep f P m T s ∂(PathVariation.bracketMeasure X P hX) =
      f (P m (partitionBoundIndex P m T - 1)) * PathVariation.bracket X P hX T +
        Finset.sum (Finset.range (partitionBoundIndex P m T - 1)) fun i ↦
          (f (P m i) - f (P m (i + 1))) *
            PathVariation.bracket X P hX (P m (i + 1)) := by
  let μ := PathVariation.bracketMeasure X P hX
  let ν : Measure NNReal := μ.restrict (Set.Icc 0 T)
  let V := PathVariation.bracket X P hX
  let N := partitionBoundIndex P m T
  let cLast : ℝ := f (P m (N - 1))
  let coeff : ℕ → ℝ := fun i ↦ f (P m i) - f (P m (i + 1))
  have hfinite : μ (Set.Icc 0 T) ≠ ⊤ := PathVariation.bracketMeasure_Icc_ne_top X P hX T
  have hμV :
      ∀ S : NNReal, V S = ∫ _ in Set.Icc 0 S, (1 : ℝ) ∂μ := by
    simpa [V, μ] using PathVariation.bracketMeasure_realizes X P hX
  have hconst :
      Integrable (fun _ : NNReal ↦ cLast) ν := by
    exact integrableOn_const hfinite
  have hindicator :
      ∀ i : ℕ,
        Integrable
          (Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ))) ν := by
    intro i
    exact (integrableOn_const (C := (1 : ℝ)) hfinite).indicator measurableSet_Icc
  have htermInt :
      ∀ i ∈ Finset.range (N - 1),
        Integrable
          (fun s : NNReal ↦
            coeff i *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s) ν := by
    intro i hi
    exact (hindicator i).const_mul (coeff i)
  have hsum :
      Integrable
        (fun s : NNReal ↦
          Finset.sum (Finset.range (N - 1)) fun i ↦
            coeff i *
              Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s) ν := by
    exact integrable_finsetSum (Finset.range (N - 1)) htermInt
  have htermEval :
      ∀ i ∈ Finset.range (N - 1),
        ∫ s, coeff i *
            Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν =
          coeff i * V (P m (i + 1)) := by
    intro i hi
    have hi_lt : i < N - 1 := Finset.mem_range.mp hi
    have hi_succ_lt : i + 1 < (N - 1) + 1 := Nat.succ_lt_succ hi_lt
    have hN : 0 < N := by
      exact lt_of_lt_of_le (Nat.zero_lt_succ i)
        (le_trans (Nat.succ_le_of_lt hi_lt) (Nat.sub_le _ _))
    have hN_eq : (N - 1) + 1 = N := Nat.sub_add_cancel (Nat.one_le_of_lt hN)
    have hi' : i + 1 < N := by
      simpa [hN_eq] using hi_succ_lt
    have hiT : P m (i + 1) ≤ T := by
      exact le_of_lt (TimePartition.point_lt_time_of_lt_boundIndex P m (i + 1) T hi')
    calc
      ∫ s, coeff i *
          Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν
          = coeff i *
              ∫ s, Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν := by
              rw [integral_const_mul]
      _ = coeff i * V (P m (i + 1)) := by
            simpa [ν] using
              congrArg (fun r : ℝ ↦ coeff i * r)
                (PathVariation.integral_prefix_of_represents μ hμV hiT)
  -- Proof comment: expand the staircase into its constant part plus finitely many prefix
  -- indicators, integrate termwise, and then rewrite each term through the bracket realization.
  calc
    ∫ s in Set.Icc 0 T, coarseIccStep f P m T s ∂μ
        = ∫ s, coarseIccStep f P m T s ∂ν := by
            rfl
    _ =
        ∫ s, (fun _ : NNReal ↦ cLast) s ∂ν +
          ∫ s,
            Finset.sum (Finset.range (N - 1)) fun i ↦
              coeff i *
                Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν := by
          change
            ∫ s,
              ((fun _ : NNReal ↦ cLast) s +
                Finset.sum (Finset.range (N - 1)) fun i ↦
                  coeff i *
                    Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s) ∂ν =
              _ + _
          rw [integral_add hconst hsum]
    _ =
        cLast * V T +
          ∫ s,
            Finset.sum (Finset.range (N - 1)) fun i ↦
              coeff i *
                Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν := by
          simpa [ν] using congrArg
            (fun r : ℝ ↦ r +
              ∫ s,
                Finset.sum (Finset.range (N - 1)) fun i ↦
                  coeff i *
                    Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν)
            (PathVariation.integral_const_of_represents μ hμV T cLast)
    _ =
        cLast * V T +
          Finset.sum (Finset.range (N - 1)) fun i ↦
            ∫ s, coeff i *
                Set.indicator (Set.Icc 0 (P m (i + 1))) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν := by
          rw [integral_finsetSum _ htermInt]
    _ =
        cLast * V T +
          Finset.sum (Finset.range (N - 1)) fun i ↦ coeff i * V (P m (i + 1)) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact htermEval i hi
    _ =
        f (P m (partitionBoundIndex P m T - 1)) * PathVariation.bracket X P hX T +
          Finset.sum (Finset.range (partitionBoundIndex P m T - 1)) fun i ↦
            (f (P m i) - f (P m (i + 1))) *
              PathVariation.bracket X P hX (P m (i + 1)) := by
          simp [V, N, cLast, coeff]

/-- If `X` has continuous square variation along the admissible
partition sequence `P`, then for every continuous `f : [0, ∞) → ℝ` the weighted quadratic
partition sums of `X` converge on `[0, T]` to the Lebesgue--Stieltjes integral of `f` against the
chosen bracket measure `PathVariation.bracketMeasure X P hX`. -/
-- For staircase weights the sums are finite linear combinations of prefix sums.
-- Uniform approximation on the closed interval and the vanishing mesh extend the limit
-- to continuous weights and their Lebesgue–Stieltjes integrals.
theorem PathVariation.tendsto_weightedSum
    (f : NNReal → ℝ) (hf : Continuous f) (X : ContinuousMap NNReal ℝ)
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (hX : HasContinuousSquareVariationAlongPartition X P) :
    ∀ T : NNReal,
      Tendsto
        (fun n : ℕ ↦ weightedPartitionQuadraticVariationApproximationUpTo f X P T n)
        atTop
        (nhds
          (∫ s in Set.Icc 0 T, f s ∂(PathVariation.bracketMeasure X P hX)))
      := by
  intro T
  let V := PathVariation.bracket X P hX
  let μ := PathVariation.bracketMeasure X P hX
  let If : ℝ := ∫ s in Set.Icc 0 T, f s ∂μ
  have hVspec : HasSquareVariationAlongPartition X P V := by
    simpa [V] using PathVariation.bracket_spec X P hX
  have hzeroMono :
      V 0 = 0 ∧ Monotone V := by
    simpa [V] using PathVariation.bracket_zero_and_monotone X P hX
  have hμV :
      ∀ S : NNReal, V S = ∫ _ in Set.Icc 0 S, (1 : ℝ) ∂μ := by
    simpa [V, μ] using PathVariation.bracketMeasure_realizes X P hX
  have hμIcc_lt_top : μ (Set.Icc 0 T) ≠ ⊤ := by
    simpa [μ] using PathVariation.bracketMeasure_Icc_ne_top X P hX T
  have hmass :
      μ.real (Set.Icc 0 T) = V T :=
    PathVariation.real_Icc_of_represents μ hμV T
  have hVT_nonneg : 0 ≤ V T := by
    rw [← hzeroMono.1]
    exact hzeroMono.2 bot_le
  let M : ℝ := V T + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    linarith
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let η : ℝ := ε / (3 * M)
  have hη_pos : 0 < η := by
    dsimp [η]
    positivity
  have hη_nonneg : 0 ≤ η := le_of_lt hη_pos
  rcases TimePartition.exists_coarseIccStep_approx f hf P T hη_pos with ⟨m, hm⟩
  let Ig : ℝ := ∫ s in Set.Icc 0 T, coarseIccStep f P m T s ∂μ
  have hcoarseTendsto :
      Tendsto
        (fun n : ℕ ↦
          weightedPartitionQuadraticVariationApproximationUpTo
            (coarseIccStep f P m T) X P T n)
        atTop
        (nhds Ig) := by
    have hlin :=
      PathVariation.tendsto_weightedSum_step
        f X P hVspec m T
    have hIg :
        Ig =
          f (P m (partitionBoundIndex P m T - 1)) * V T +
            Finset.sum (Finset.range (partitionBoundIndex P m T - 1)) fun i ↦
              (f (P m i) - f (P m (i + 1))) * V (P m (i + 1)) := by
      simpa [Ig, V, μ] using PathVariation.integral_step_eq f X P hX m T
    simpa [Ig, V, hIg] using hlin
  have heventMass :
      ∀ᶠ n in atTop,
        weightedPartitionQuadraticVariationApproximationUpTo (fun _ ↦ (1 : ℝ)) X P T n ≤ M := by
    filter_upwards
      [PathVariation.eventually_weightedSum_one_le
        X P hVspec T] with n hn
    simpa [M, abs_of_nonneg hVT_nonneg] using hn
  have hcoarseInt :
      IntegrableOn (coarseIccStep f P m T) (Set.Icc 0 T) μ := by
    simpa [μ] using
      PathVariation.integrableOn_step f X P hX m T
  have hfInt :
      IntegrableOn f (Set.Icc 0 T) μ := by
    have honeInt : IntegrableOn (fun _ : NNReal ↦ (1 : ℝ)) (Set.Icc 0 T) μ := by
      refine μ.integrableOn_of_bounded (s := Set.Icc 0 T) (f := fun _ : NNReal ↦ (1 : ℝ))
        hμIcc_lt_top aestronglyMeasurable_const (M := 1) ?_
      exact ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by simp
    simpa using
      honeInt.continuousOn_mul_of_subset hf.continuousOn isCompact_Icc measurableSet_Icc
        subset_rfl
  have hIgIf_sub :
      ∫ s in Set.Icc 0 T, (coarseIccStep f P m T s - f s) ∂μ = Ig - If := by
    simpa [Ig, If] using integral_sub hcoarseInt hfInt
  have hIgIf_le :
      |Ig - If| ≤ η * V T := by
    have hpointwise :
        ∀ s ∈ Set.Icc 0 T, ‖coarseIccStep f P m T s - f s‖ ≤ η := by
      intro s hs
      simpa [Real.norm_eq_abs, abs_sub_comm] using hm s hs
    have hnorm :
        ‖∫ s in Set.Icc 0 T, (coarseIccStep f P m T s - f s) ∂μ‖ ≤
          η * μ.real (Set.Icc 0 T) :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hμIcc_lt_top.lt_top hpointwise
    simpa [Real.norm_eq_abs, hIgIf_sub, hmass] using hnorm
  have hη_mul_M : η * M = ε / 3 := by
    calc
      η * M = (ε / (3 * M)) * M := by rfl
      _ = ε / 3 := by
            field_simp [hM_pos.ne']
  have hIgIf_small : |Ig - If| ≤ ε / 3 := by
    have hVT_le_M : V T ≤ M := by
      dsimp [M]
      linarith
    calc
      |Ig - If| ≤ η * V T := hIgIf_le
      _ ≤ η * M := by
            gcongr
      _ = ε / 3 := hη_mul_M
  have hcoarseEvent :
      ∀ᶠ n in atTop,
        dist
            (weightedPartitionQuadraticVariationApproximationUpTo
              (coarseIccStep f P m T) X P T n)
            Ig < ε / 3 :=
    Filter.eventually_atTop.2 (Metric.tendsto_atTop.1 hcoarseTendsto (ε / 3) (by positivity))
  rcases Filter.eventually_atTop.1 heventMass with ⟨Nmass, hNmass⟩
  rcases Filter.eventually_atTop.1 hcoarseEvent with ⟨Ncoarse, hNcoarse⟩
  refine ⟨max Nmass Ncoarse, ?_⟩
  intro n hn
  have hnMass := hNmass n (le_trans (le_max_left _ _) hn)
  have hnCoarse := hNcoarse n (le_trans (le_max_right _ _) hn)
  have hsumDiff :
      |weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
          weightedPartitionQuadraticVariationApproximationUpTo
            (coarseIccStep f P m T) X P T n| ≤
        ε / 3 := by
    have hbase :=
      PathVariation.abs_weightedSum_sub_le
        f (coarseIccStep f P m T) X P T η hm n
    calc
      |weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
          weightedPartitionQuadraticVariationApproximationUpTo
            (coarseIccStep f P m T) X P T n|
          ≤ η *
              weightedPartitionQuadraticVariationApproximationUpTo
                (fun _ ↦ (1 : ℝ)) X P T n := hbase
      _ ≤ η * M := by
            exact mul_le_mul_of_nonneg_left hnMass hη_nonneg
      _ = ε / 3 := hη_mul_M
  have hcoarseAbs :
      |weightedPartitionQuadraticVariationApproximationUpTo
          (coarseIccStep f P m T) X P T n - Ig| < ε / 3 := by
    simpa [Real.dist_eq, abs_sub_comm] using hnCoarse
  have htriangle :
      |weightedPartitionQuadraticVariationApproximationUpTo f X P T n - If| <
        ε := by
    calc
      |weightedPartitionQuadraticVariationApproximationUpTo f X P T n - If|
          =
            |(weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
                weightedPartitionQuadraticVariationApproximationUpTo
                  (coarseIccStep f P m T) X P T n) +
              ((weightedPartitionQuadraticVariationApproximationUpTo
                  (coarseIccStep f P m T) X P T n - Ig) + (Ig - If))| := by
                ring_nf
      _ ≤
          |weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
              weightedPartitionQuadraticVariationApproximationUpTo
                (coarseIccStep f P m T) X P T n| +
            |(weightedPartitionQuadraticVariationApproximationUpTo
                (coarseIccStep f P m T) X P T n - Ig) + (Ig - If)| := by
              simpa [Real.norm_eq_abs, add_assoc] using
                norm_add_le
                  (weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
                    weightedPartitionQuadraticVariationApproximationUpTo
                      (coarseIccStep f P m T) X P T n)
                  ((weightedPartitionQuadraticVariationApproximationUpTo
                      (coarseIccStep f P m T) X P T n - Ig) + (Ig - If))
      _ ≤
          |weightedPartitionQuadraticVariationApproximationUpTo f X P T n -
              weightedPartitionQuadraticVariationApproximationUpTo
                (coarseIccStep f P m T) X P T n| +
            (|weightedPartitionQuadraticVariationApproximationUpTo
                (coarseIccStep f P m T) X P T n - Ig| + |Ig - If|) := by
              gcongr
              simpa [Real.norm_eq_abs] using
                norm_add_le
                  (weightedPartitionQuadraticVariationApproximationUpTo
                    (coarseIccStep f P m T) X P T n - Ig)
                  (Ig - If)
      _ < ε := by
        linarith
  simpa [If, Real.dist_eq] using htriangle
