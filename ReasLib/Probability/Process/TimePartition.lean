/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Admissible time partitions

An admissible sequence of partitions of nonnegative time has nested point sets,
strictly increasing unbounded rows starting at zero, and mesh tending to zero.
The dyadic rows with spacing `2⁻ⁿ` give an example. The module locates the
points adjacent to a time horizon, bounds the lengths of clipped cells by the
mesh, and shows that the sum of path increments over a truncated row telescopes
to the endpoint increment.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

noncomputable section

variable (P : ℕ → ℕ → NNReal)

/-- The point set of the `n`-th time partition associated with the sequence `P`. -/
def partitionPointSet (n : ℕ) : Set NNReal :=
  Set.range (P n)

/-- The mesh of the `n`-th time partition is the supremum of the extended distances between
successive times in the row. It takes values in `ℝ≥0∞`, with infinite mesh for unbounded
successive gaps. -/
def partitionMesh (n : ℕ) : ℝ≥0∞ :=
  ⨆ k : ℕ, edist (P n k) (P n (k + 1))

/-- The truncated partition `P^n_{S,T} = P^n ∩ [S, T)`. -/
def partitionSlice (n : ℕ) (S T : NNReal) : Set NNReal :=
  partitionPointSet P n ∩ Set.Ico S T

/-- The initial truncation `P^n_T = P^n ∩ [0, T)`. -/
def partitionInitialSegment (n : ℕ) (T : NNReal) : Set NNReal :=
  partitionSlice P n 0 T

/-- At the `k`-th time in row `n`, the next indexed time clipped at the horizon `T` is
`min (P n (k + 1)) T`. -/
def partitionNextPointUpTo (n k : ℕ) (T : NNReal) : NNReal :=
  min (P n (k + 1)) T

/-- A sequence `P n k` of nonnegative times is admissible when each row starts at `0`,
is strictly increasing and tends to infinity, the row point sets are nested, and the mesh
tends to `0` as `n → ∞`. -/
class IsAdmissiblePartitionSequence (P : ℕ → ℕ → NNReal) : Prop where
  /-- Every partition starts at the initial time `0`. -/
  zero_eq : ∀ n : ℕ, P n 0 = 0
  /-- For each `n`, the partition times form a strictly increasing sequence. -/
  strictMono : ∀ n : ℕ, StrictMono (P n)
  /-- The partitions are increasing with respect to refinement. -/
  nested : ∀ n : ℕ, partitionPointSet P n ⊆ partitionPointSet P (n + 1)
  /-- Each partition row tends to infinity, so the supremum of its times in `ℝ≥0∞` is `∞`. -/
  tendsto_atTop : ∀ n : ℕ, Tendsto (P n) atTop atTop
  /-- The mesh size of the partitions converges to `0` in `ℝ≥0∞`. -/
  mesh_tendsto_zero : Tendsto (fun n : ℕ ↦ partitionMesh P n) atTop (𝓝 0)

variable [hP : IsAdmissiblePartitionSequence P]

/-- In an admissible partition sequence, each fixed row is strictly increasing. -/
theorem instStrictMono_of_isAdmissiblePartitionSequence (n : ℕ) :
    StrictMono (P n) :=
  hP.strictMono n

/-- Every admissible partition row eventually reaches any prescribed time horizon `T`. -/
theorem exists_partition_index_le_time (n : ℕ) (T : NNReal) :
    ∃ k : ℕ, T ≤ P n k := by
  -- The admissibility data makes the fixed row `P n` tend to `∞`.
  have hrow : Tendsto (P n) atTop atTop := hP.tendsto_atTop n
  -- Extract an index where the row has crossed the threshold `T`.
  rcases Filter.exists_le_of_tendsto_atTop hrow 0 T with ⟨k, _, hk⟩
  exact ⟨k, hk⟩

/-- The first index in the `n`-th partition row whose time is at least `T`. -/
def partitionBoundIndex (n : ℕ) (T : NNReal) : ℕ :=
  Nat.find <| exists_partition_index_le_time P n T

/-- The partition time at the first reaching index is at least the horizon `T`. -/
theorem le_partitionBoundIndex_time (n : ℕ) (T : NNReal) :
    T ≤ P n (partitionBoundIndex P n T) :=
  Nat.find_spec <| exists_partition_index_le_time P n T

/-- In an admissible partition row, an index precedes the first reaching index for `T`
exactly when its time is strictly below `T`. -/
theorem lt_partitionBoundIndex_iff (n k : ℕ) (T : NNReal) :
    k < partitionBoundIndex P n T ↔ P n k < T := by
  constructor
  · intro hk
    exact lt_of_not_ge (Nat.find_min (exists_partition_index_le_time P n T) hk)
  · intro hk
    apply lt_of_not_ge
    intro hindex
    exact (not_le_of_gt hk) ((le_partitionBoundIndex_time P n T).trans
      ((hP.strictMono n).monotone hindex))

/-- The truncation index at the horizon `0` is the initial index
`0`. -/
lemma TimePartition.boundIndex_zero
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P] (n : ℕ) :
    partitionBoundIndex P n 0 = 0 := by
  -- Proof comment: admissibility gives `P n 0 = 0`, so the least row index reaching `0` is
  -- already the initial one.
  apply Nat.le_antisymm
  · change Nat.find (exists_partition_index_le_time P n 0) ≤ 0
    refine Nat.find_min' (exists_partition_index_le_time P n 0) ?_
    rw [IsAdmissiblePartitionSequence.zero_eq (P := P) n]
  · exact Nat.zero_le _

/-- Every left endpoint that appears before
`partitionBoundIndex P n T` lies strictly below `T`. -/
lemma TimePartition.point_lt_time_of_lt_boundIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    P n k < T := by
  exact (lt_partitionBoundIndex_iff P n k T).1 hk

/-- Every left endpoint that contributes to the truncated weighted
quadratic sum up to `T` belongs to `Set.Icc 0 T`. -/
lemma TimePartition.point_mem_Icc_of_lt_boundIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    P n k ∈ Set.Icc 0 T := by
  -- Combine nonnegativity in `NNReal` with the strict upper bound from the previous lemma.
  constructor
  · exact bot_le
  · exact le_of_lt (TimePartition.point_lt_time_of_lt_boundIndex P n k T hk)

/-- Every coarse endpoint from the `m`-th partition row reappears in
every finer row. -/
lemma TimePartition.exists_refinementIndex
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (m i n : ℕ) (hmn : m ≤ n) :
    ∃ j : ℕ, P n j = P m i := by
  -- Move the coarse endpoint through the nested partition-point sets until row `n`.
  induction hmn with
  | refl =>
      exact ⟨i, rfl⟩
  | @step n hmn ih =>
      rcases ih with ⟨j, hj⟩
      have hmem : P m i ∈ partitionPointSet P (n + 1) := by
        exact hP.nested n ⟨j, hj⟩
      rcases hmem with ⟨j', hj'⟩
      exact ⟨j', hj'⟩

/-- The index of the coarse endpoint `P m i` in row `n` when `m ≤ n`, and `0` otherwise. -/
def TimePartition.refinementIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (m i n : ℕ) : ℕ :=
  if hmn : m ≤ n then Classical.choose (TimePartition.exists_refinementIndex P m i n hmn) else 0

/-- The chosen refinement index really evaluates to the original
coarse endpoint. -/
lemma TimePartition.refinementIndex_spec
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (m i n : ℕ) (hmn : m ≤ n) :
    P n (TimePartition.refinementIndex P m i n) = P m i := by
  -- Unfold the choice and read off the witness equation.
  rw [TimePartition.refinementIndex, dite_eq_left hmn]
  exact Classical.choose_spec (TimePartition.exists_refinementIndex P m i n hmn)

/-- Any partition point strictly before `T` occurs strictly before
the truncation index `partitionBoundIndex P n T`. -/
lemma lt_partitionBoundIndex_of_partitionPoint_lt_time
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n j : ℕ) (T : NNReal) (hjT : P n j < T) :
    j < partitionBoundIndex P n T := by
  exact (lt_partitionBoundIndex_iff P n j T).2 hjT

/-- If the horizon is itself the partition point `P n k`, then the
truncation index is exactly `k`. -/
lemma partitionBoundIndex_eq_of_partitionPoint
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n k : ℕ) :
    partitionBoundIndex P n (P n k) = k := by
  apply Nat.le_antisymm
  · -- Proof comment: `k` itself reaches the horizon `P n k`.
    simpa [partitionBoundIndex] using
      (Nat.find_min' (exists_partition_index_le_time P n (P n k))
        (show P n k ≤ P n k from le_rfl))
  · -- Proof comment: any smaller index still lies strictly before `P n k`.
    exact Nat.le_of_not_gt fun hklt ↦
      (not_lt_of_ge (le_partitionBoundIndex_time P n (P n k)))
        ((hP.strictMono n) hklt)

/-- The truncation index is monotone in the time horizon. -/
lemma TimePartition.boundIndex_monotone
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n : ℕ) {S T : NNReal} (hST : S ≤ T) :
    partitionBoundIndex P n S ≤ partitionBoundIndex P n T := by
  -- Proof comment: the index that already reaches `T` also reaches every smaller horizon `S`.
  refine Nat.find_min' (exists_partition_index_le_time P n S) ?_
  exact le_trans hST (le_partitionBoundIndex_time P n T)

/-- The predecessor partition point immediately before the truncation
time `T` in the `n`-th row. When `partitionBoundIndex P n T = 0`, this defaults to the initial
point `P n 0 = 0`. -/
def partitionPredecessorPoint
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n : ℕ) (T : NNReal) : NNReal :=
  P n (partitionBoundIndex P n T - 1)

/-- The predecessor partition point lies in `[0,T]`. -/
lemma partitionPredecessorPoint_le_time
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n : ℕ) (T : NNReal) :
    partitionPredecessorPoint P n T ≤ T := by
  rcases Nat.eq_zero_or_pos (partitionBoundIndex P n T) with hidx | hidx
  · -- Proof comment: if the truncation index is `0`, then `T` is already the initial time.
    have hzero : P n 0 = 0 := hP.zero_eq n
    have hT0 : T = 0 := by
      have hle0 : T ≤ P n 0 := by
        simpa [hidx] using le_partitionBoundIndex_time P n T
      have hle0' : T ≤ 0 := by simpa [hzero] using hle0
      exact le_antisymm hle0' bot_le
    have hidx0 : partitionBoundIndex P n 0 = 0 := by
      simpa [hT0] using hidx
    simp [partitionPredecessorPoint, hidx0, hT0, hzero]
  · -- Proof comment: otherwise the predecessor is the row entry immediately before the first
    -- point that reaches `T`.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, partitionBoundIndex P n T = k + 1 :=
      ⟨partitionBoundIndex P n T - 1, (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt : k < partitionBoundIndex P n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hk_time : P n k < T :=
      TimePartition.point_lt_time_of_lt_boundIndex P n k T hk_lt
    have hpred : partitionPredecessorPoint P n T = P n k := by
      simp [partitionPredecessorPoint, hk]
    simpa [hpred] using le_of_lt hk_time

/-- A clipped successor interval in the `n`-th row has size at most
one mesh width whenever its left endpoint lies before `T`. -/
lemma TimePartition.edist_nextPointUpTo_le_mesh
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    edist (P n k) (partitionNextPointUpTo P n k T) ≤ partitionMesh P n := by
  have hleft :
      P n k ≤ partitionNextPointUpTo P n k T := by
    rw [partitionNextPointUpTo]
    refine le_min ?_ ?_
    · exact le_of_lt ((hP.strictMono n) (Nat.lt_succ_self k))
    · exact le_of_lt (TimePartition.point_lt_time_of_lt_boundIndex P n k T hk)
  have hright :
      partitionNextPointUpTo P n k T ≤ P n (k + 1) := by
    rw [partitionNextPointUpTo]
    exact min_le_left _ _
  have hdist :
      edist (P n k) (partitionNextPointUpTo P n k T) ≤ edist (P n k) (P n (k + 1)) := by
    have hsucc :
        P n k < P n (k + 1) := by
      exact (hP.strictMono n) (Nat.lt_succ_self k)
    rw [edist_nndist, edist_nndist, NNReal.nndist_eq, NNReal.nndist_eq,
      tsub_eq_zero_of_le hleft, tsub_eq_zero_of_le (le_of_lt hsucc), max_eq_right, max_eq_right]
    · exact_mod_cast tsub_le_tsub_right hright _
    · simp
    · simp
  calc
    edist (P n k) (partitionNextPointUpTo P n k T)
        ≤ edist (P n k) (P n (k + 1)) := hdist
    _ ≤ partitionMesh P n := by
      rw [partitionMesh]
      exact le_iSup (fun j ↦ edist (P n j) (P n (j + 1))) k

/-- The predecessor partition point lies within one mesh width of the
horizon. -/
lemma partitionPredecessorPointWithinMesh
    (P : ℕ → ℕ → NNReal) [hP : IsAdmissiblePartitionSequence P]
    (n : ℕ) (T : NNReal) :
    edist (partitionPredecessorPoint P n T) T ≤ partitionMesh P n := by
  rcases Nat.eq_zero_or_pos (partitionBoundIndex P n T) with hidx | hidx
  · -- Proof comment: when the truncation index is `0`, admissibility again forces `T = 0`.
    have hzero : P n 0 = 0 := hP.zero_eq n
    have hT0 : T = 0 := by
      have hle0 : T ≤ P n 0 := by
        simpa [hidx] using le_partitionBoundIndex_time P n T
      have hle0' : T ≤ 0 := by simpa [hzero] using hle0
      exact le_antisymm hle0' bot_le
    have hidx0 : partitionBoundIndex P n 0 = 0 := by
      simpa [hT0] using hidx
    simp [partitionPredecessorPoint, hidx0, hT0, hzero]
  · -- Proof comment: identify the predecessor with a partition point and rewrite the clipped
    -- successor to `T`, so the one-mesh interval estimate applies directly.
    obtain ⟨k, hk⟩ : ∃ k : ℕ, partitionBoundIndex P n T = k + 1 :=
      ⟨partitionBoundIndex P n T - 1, (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt : k < partitionBoundIndex P n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hT_le_next : T ≤ P n (k + 1) := by
      simpa [hk] using le_partitionBoundIndex_time P n T
    have hpred : partitionPredecessorPoint P n T = P n k := by
      simp [partitionPredecessorPoint, hk]
    have hnext : partitionNextPointUpTo P n k T = T := by
      rw [partitionNextPointUpTo, min_eq_right hT_le_next]
    simpa [hpred, hnext] using
      TimePartition.edist_nextPointUpTo_le_mesh P n k T hk_lt

/-- After reindexing a coarse endpoint inside a finer row, the next
clipped successor still lies within one mesh width of that coarse endpoint. -/
lemma TimePartition.edist_refinementNext_le_mesh
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (m i n : ℕ) (T : NNReal) (hmn : m ≤ n) (hiT : P m i < T) :
    edist (P m i)
        (partitionNextPointUpTo P n (TimePartition.refinementIndex P m i n) T) ≤
      partitionMesh P n := by
  let j := TimePartition.refinementIndex P m i n
  have hjEq : P n j = P m i :=
    TimePartition.refinementIndex_spec P m i n hmn
  have hjT : P n j < T := by
    simpa [hjEq] using hiT
  have hjBound : j < partitionBoundIndex P n T :=
    lt_partitionBoundIndex_of_partitionPoint_lt_time P n j T hjT
  -- Rewrite the coarse endpoint through the chosen refinement index and apply the one-mesh bound.
  simpa [j, hjEq] using
    TimePartition.edist_nextPointUpTo_le_mesh P n
      (TimePartition.refinementIndex P m i n) T hjBound

/-- The dyadic time partition sequence on `[0, ∞)`, whose `n`-th row consists of the times
`k 2^{-n}` for natural indices `k`. -/
def dyadicTimePartition (n k : ℕ) : NNReal :=
  (k : NNReal) / (2 : NNReal) ^ n

/-- A nonnegative time belongs to the `n`-th dyadic partition exactly when it is a multiple of
the mesh size `2^{-n}` with a natural-number coefficient. -/
theorem mem_partitionPointSet_dyadicTimePartition_iff {n : ℕ} {t : NNReal} :
    t ∈ partitionPointSet dyadicTimePartition n ↔
      ∃ k : ℕ, t = (k : NNReal) / (2 : NNReal) ^ n := by
  change t ∈ Set.range (dyadicTimePartition n) ↔
    ∃ k : ℕ, t = (k : NNReal) / (2 : NNReal) ^ n
  simp [dyadicTimePartition, eq_comm]

/-- Successive points in the `n`-th dyadic row have constant extended distance
`((2 : ℝ≥0∞)⁻¹)^n`. -/
theorem edist_dyadicTimePartition_succ (n k : ℕ) :
    edist (dyadicTimePartition n k) (dyadicTimePartition n (k + 1)) =
      ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have hpow : 0 < (2 : NNReal) ^ n := by positivity
  have hle : dyadicTimePartition n k ≤ dyadicTimePartition n (k + 1) := by
    unfold dyadicTimePartition
    exact (div_le_div_iff_of_pos_right hpow).2 (by exact_mod_cast Nat.le_succ k)
  have hgap : dyadicTimePartition n (k + 1) - dyadicTimePartition n k =
      1 / (2 : NNReal) ^ n := by
    rw [dyadicTimePartition, dyadicTimePartition, Nat.cast_add, Nat.cast_one, add_div,
      add_tsub_cancel_left]
  rw [edist_nndist, NNReal.nndist_eq, tsub_eq_zero_of_le hle, zero_max, hgap,
    ENNReal.coe_div hpow.ne', ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat,
    one_div, ENNReal.inv_pow]

/-- The mesh of the `n`-th dyadic partition is the common size `((2 : ℝ≥0∞)⁻¹)^n` of
its successive gaps. -/
theorem partitionMesh_dyadicTimePartition (n : ℕ) :
    partitionMesh dyadicTimePartition n = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  rw [partitionMesh]
  simp only [edist_dyadicTimePartition_succ, iSup_const]

/-- The mesh of the dyadic partitions decays geometrically to `0` in `ℝ≥0∞`. -/
theorem tendsto_partitionMesh_dyadicTimePartition :
    Tendsto (fun n : ℕ ↦ partitionMesh dyadicTimePartition n) atTop (𝓝 0) := by
  have hhalf : ((2 : ℝ≥0∞)⁻¹) < 1 := by simp
  simpa only [partitionMesh_dyadicTimePartition] using
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf

/-- The dyadic time partitions form an admissible partition sequence. Each row starts at zero,
increases strictly to infinity, and is contained in the next row. The mesh tends to zero. -/
instance instIsAdmissiblePartitionSequenceDyadicTimePartition :
    IsAdmissiblePartitionSequence dyadicTimePartition where
  zero_eq n := by simp [dyadicTimePartition]
  strictMono n := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hpow : 0 < (2 : NNReal) ^ n := by positivity
    unfold dyadicTimePartition
    exact (div_lt_div_iff_of_pos_right hpow).2 (by exact_mod_cast Nat.lt_succ_self k)
  nested n := by
    intro t ht
    obtain ⟨k, rfl⟩ := mem_partitionPointSet_dyadicTimePartition_iff.mp ht
    refine mem_partitionPointSet_dyadicTimePartition_iff.mpr ⟨2 * k, ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ, mul_comm ((2 : NNReal) ^ n) 2,
      mul_div_mul_left _ _ (by norm_num : (2 : NNReal) ≠ 0)]
  tendsto_atTop n := by
    have hpow : 0 < (2 : NNReal) ^ n := by positivity
    exact (tendsto_natCast_atTop_atTop (R := NNReal)).atTop_div_const hpow
  mesh_tendsto_zero := tendsto_partitionMesh_dyadicTimePartition

namespace TimePartition

/-- Every partition point that contributes to the truncated sum up to
`T` lies strictly before `T`. -/
lemma partitionPoint_lt_time_of_lt_truncationBoundIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    P n k < T :=
  (lt_partitionBoundIndex_iff P n k T).mp hk

/-- Every partition point that contributes to the truncated sum up to
`T` belongs to `Set.Icc 0 T`. -/
lemma partitionPoint_mem_Icc_of_lt_truncationBoundIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    P n k ∈ Set.Icc 0 T := by
  constructor
  · exact bot_le
  · exact le_of_lt (partitionPoint_lt_time_of_lt_truncationBoundIndex P n k T hk)

/-- Every clipped interval from `P n k` to
`partitionNextPointUpTo P n k T` still lies in `Set.Icc 0 T`. -/
theorem partitionNextPointUpTo_mem_Icc_of_lt_partitionBoundIndex
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (_hk : k < partitionBoundIndex P n T) :
    partitionNextPointUpTo P n k T ∈ Set.Icc 0 T := by
  -- The clipped successor is the minimum of the next partition point and `T`.
  constructor
  · exact bot_le
  · simp [partitionNextPointUpTo]

/-- Every clipped interval from `P n k` to
`partitionNextPointUpTo P n k T` has size at most one mesh width. -/
lemma edist_partitionPoint_partitionNextPointUpTo_le_truncationMesh
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (n k : ℕ) (T : NNReal) (hk : k < partitionBoundIndex P n T) :
    edist (P n k) (partitionNextPointUpTo P n k T) ≤ partitionMesh P n := by
  have hleft : P n k ≤ partitionNextPointUpTo P n k T := by
    rw [partitionNextPointUpTo]
    refine le_min ?_ ?_
    · exact le_of_lt ((instStrictMono_of_isAdmissiblePartitionSequence (P := P) n)
        (Nat.lt_succ_self k))
    · exact (partitionPoint_mem_Icc_of_lt_truncationBoundIndex P n k T hk).2
  have hright : partitionNextPointUpTo P n k T ≤ P n (k + 1) := by
    rw [partitionNextPointUpTo]
    exact min_le_left _ _
  have hdist :
      edist (P n k) (partitionNextPointUpTo P n k T) ≤ edist (P n k) (P n (k + 1)) := by
    have hsucc : P n k < P n (k + 1) := by
      exact (instStrictMono_of_isAdmissiblePartitionSequence (P := P) n) (Nat.lt_succ_self k)
    rw [edist_nndist, edist_nndist, NNReal.nndist_eq, NNReal.nndist_eq,
      tsub_eq_zero_of_le hleft, tsub_eq_zero_of_le (le_of_lt hsucc), max_eq_right, max_eq_right]
    · exact_mod_cast tsub_le_tsub_right hright _
    · simp
    · simp
  calc
    edist (P n k) (partitionNextPointUpTo P n k T)
        ≤ edist (P n k) (P n (k + 1)) := hdist
    _ ≤ partitionMesh P n := by
      rw [partitionMesh]
      exact le_iSup (fun j ↦ edist (P n j) (P n (j + 1))) k

/-- Summing the clipped increments of a continuous path along one
partition row telescopes to the endpoint increment on `[0,T]`. -/
theorem partitionIncrementSum_eq_endpointIncrement
    (G : C(NNReal, ℝ)) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (T : NNReal) (n : ℕ) :
    Finset.sum (Finset.range (partitionBoundIndex P n T)) (fun k ↦
        G (partitionNextPointUpTo P n k T) - G (P n k)) =
      G T - G 0 := by
  let m := partitionBoundIndex P n T
  -- Proof comment: split off the final clipped increment; before that index the row telescopes,
  -- and the final clipped successor is exactly `T`.
  by_cases hm : m = 0
  · have hT0 : T = 0 := by
      have hle : T ≤ P n 0 := by
        simpa [m, hm] using le_partitionBoundIndex_time P n T
      simpa [IsAdmissiblePartitionSequence.zero_eq (P := P) n] using hle
    have hm0 : partitionBoundIndex P n T = 0 := by
      simpa [m] using hm
    rw [hm0, Finset.sum_range_zero, hT0]
    ring
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hkm : partitionBoundIndex P n T = k.succ := by
      simpa [m] using hk
    have hsum :
        ∀ r : ℕ,
          Finset.sum (Finset.range r) (fun j ↦ G (P n (j + 1)) - G (P n j)) =
            G (P n r) - G (P n 0) := by
      intro r
      induction r with
      | zero =>
          simp
      | succ r ihr =>
          rw [Finset.sum_range_succ, ihr]
          abel
    rw [hkm, Finset.sum_range_succ]
    have hprefix :
        Finset.sum (Finset.range k) (fun j ↦ G (partitionNextPointUpTo P n j T) - G (P n j)) =
          G (P n k) - G (P n 0) := by
      -- Before the final contributing index, truncation is inactive.
      have hraw :
          Finset.sum (Finset.range k) (fun j ↦ G (partitionNextPointUpTo P n j T) - G (P n j)) =
            Finset.sum (Finset.range k) (fun j ↦ G (P n (j + 1)) - G (P n j)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj_lt : j + 1 < partitionBoundIndex P n T := by
          simpa [m, hk] using Nat.succ_lt_succ (Finset.mem_range.mp hj)
        have hnext : partitionNextPointUpTo P n j T = P n (j + 1) := by
          rw [partitionNextPointUpTo, min_eq_left]
          exact le_of_lt (partitionPoint_lt_time_of_lt_truncationBoundIndex P n (j + 1) T hj_lt)
        rw [hnext]
      exact hraw.trans (hsum k)
    have hlast : G (partitionNextPointUpTo P n k T) - G (P n k) = G T - G (P n k) := by
      -- The last clipped successor is exactly `T`.
      have hnext : partitionNextPointUpTo P n k T = T := by
        rw [partitionNextPointUpTo, min_eq_right]
        simpa [m, hk] using le_partitionBoundIndex_time P n T
      rw [hnext]
    rw [hprefix, hlast]
    simp [IsAdmissiblePartitionSequence.zero_eq (P := P) n]

end TimePartition
