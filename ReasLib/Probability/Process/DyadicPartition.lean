/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.TimePartition
public import Mathlib.Algebra.Order.Floor.Semiring
public import ReasLib.Topology.NNReal
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic time partitions

The level-`n` dyadic grid has points `k / 2^n` and mesh `2^(-n)).
On a finite horizon, the first grid index reaching the endpoint is given
by rounding up. Clipping the grid at that endpoint preserves refinement.
The module bounds adjacent gaps and the errors of rounded-up and
predecessor approximations by the mesh, which tends to zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

noncomputable section

namespace TimePartition

/-- The dyadic partition sequence on `[0, ∞)`, whose `n`-th row
consists of the times `k 2^{-n}`. -/
def dyadicPartitionSequence (n k : ℕ) : NNReal :=
  (k : NNReal) / (2 : NNReal) ^ n

/-- Successive points in the `n`-th dyadic row are separated by the
constant gap `((2 : ℝ≥0∞)⁻¹)^n`. -/
lemma dyadicPartitionSequence_succGap (n k : ℕ) :
    edist (dyadicPartitionSequence n k) (dyadicPartitionSequence n (k + 1)) =
      (((2 : ℝ≥0∞)⁻¹) ^ n) := by
  have hpow : (2 : NNReal) ^ n ≠ 0 := by
    positivity
  have hle : dyadicPartitionSequence n k ≤ dyadicPartitionSequence n (k + 1) := by
    -- The dyadic row is increasing because the denominator is fixed and positive.
    rw [dyadicPartitionSequence, dyadicPartitionSequence]
    exact (div_le_div_iff_of_pos_right (show 0 < (2 : NNReal) ^ n by positivity)).2 <| by
      exact_mod_cast Nat.le_succ k
  rw [edist_nndist, NNReal.nndist_eq, tsub_eq_zero_of_le hle]
  rw [max_eq_right]
  · -- After removing the trivial branch of the max, the remaining difference is `1 / 2^n`.
    calc
      ↑(dyadicPartitionSequence n (k + 1) - dyadicPartitionSequence n k : NNReal)
          = ↑(((((k : NNReal) + 1) / (2 : NNReal) ^ n) - ((k : NNReal) / (2 : NNReal) ^ n)) :
              NNReal) := by
                simp [dyadicPartitionSequence, Nat.cast_add]
      _ = ↑((((k : NNReal) / (2 : NNReal) ^ n) + (1 / (2 : NNReal) ^ n) -
            ((k : NNReal) / (2 : NNReal) ^ n)) : NNReal) := by
                rw [add_div]
      _ = ↑((1 / (2 : NNReal) ^ n : NNReal)) := by
                rw [add_tsub_cancel_left]
      _ = (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ n := by
                simp only [ENNReal.coe_div hpow, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_ofNat]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by
                rw [div_eq_mul_inv, one_mul, ENNReal.inv_pow]
  · positivity

/-- The mesh of the `n`-th dyadic partition is its common gap size. -/
lemma partitionMesh_dyadicPartitionSequence (n : ℕ) :
    partitionMesh dyadicPartitionSequence n = (((2 : ℝ≥0∞)⁻¹) ^ n) := by
  -- Every term in the defining supremum is the same dyadic gap.
  rw [partitionMesh]
  simp only [dyadicPartitionSequence_succGap, iSup_const]

/-- The dyadic mesh decays geometrically to `0` in `ℝ≥0∞`. -/
lemma tendsto_partitionMesh_dyadicPartitionSequence :
    Tendsto (fun n : ℕ ↦ partitionMesh dyadicPartitionSequence n) atTop (nhds 0) := by
  -- Rewrite the mesh in closed form and apply the standard ENNReal geometric limit theorem.
  have hlt : ((2 : ℝ≥0∞)⁻¹) < 1 := by
    simp
  simpa only [partitionMesh_dyadicPartitionSequence] using
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) hlt)

/-- The dyadic time partitions form an admissible partition sequence. -/
theorem dyadicPartitionSequence_isAdmissible :
    IsAdmissiblePartitionSequence dyadicPartitionSequence := by
  refine
    { zero_eq := ?_
      strictMono := ?_
      nested := ?_
      tendsto_atTop := ?_
      mesh_tendsto_zero := tendsto_partitionMesh_dyadicPartitionSequence }
  · intro n
    simp [dyadicPartitionSequence]
  · intro n
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hpow : 0 < (2 : NNReal) ^ n := by
      positivity
    have hk : (k : NNReal) < ((k + 1 : ℕ) : NNReal) := by
      exact_mod_cast Nat.lt_succ_self k
    rw [dyadicPartitionSequence, dyadicPartitionSequence]
    exact (div_lt_div_iff_of_pos_right hpow).2 hk
  · intro n t ht
    rcases (Set.mem_range.mp <| by simpa [partitionPointSet] using ht) with ⟨k, rfl⟩
    change dyadicPartitionSequence n k ∈ Set.range (dyadicPartitionSequence (n + 1))
    refine ⟨2 * k, ?_⟩
    rw [dyadicPartitionSequence, dyadicPartitionSequence, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ, mul_comm ((2 : NNReal) ^ n), mul_div_mul_left _ _ (by norm_num)]
  · intro n
    change Tendsto (fun k : ℕ ↦ (k : NNReal) / (2 : NNReal) ^ n) atTop atTop
    simpa only [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop.atTop_mul_const
        (show 0 < ((2 : NNReal) ^ n)⁻¹ by positivity))

/-- The dyadic time partitions give a canonical admissible partition sequence. -/
instance instIsAdmissiblePartitionSequenceDyadicPartitionSequence :
    IsAdmissiblePartitionSequence dyadicPartitionSequence :=
  dyadicPartitionSequence_isAdmissible

/-- The first dyadic partition index that reaches time `0` is `0`. -/
lemma dyadicPartitionBoundIndex_zero (n : ℕ) :
    partitionBoundIndex dyadicPartitionSequence n 0 = 0 := by
  apply Nat.le_zero.mp
  exact Nat.find_min' (exists_partition_index_le_time dyadicPartitionSequence n 0)
    (by simp [dyadicPartitionSequence])

/-- The dyadic truncation index is monotone in the time horizon. -/
lemma dyadicPartitionBoundIndex_monotone (n : ℕ) :
    Monotone (fun T ↦ partitionBoundIndex dyadicPartitionSequence n T) := by
  intro s t hst
  -- Proof comment: the witness for `t` is also a valid witness for every smaller `s`.
  exact
    Nat.find_min'
      (exists_partition_index_le_time dyadicPartitionSequence n s)
      (le_trans hst
        (le_partitionBoundIndex_time dyadicPartitionSequence n t))

/-- The predecessor of the dyadic truncation index is the boundary point
whose distance to `T` is controlled by the dyadic mesh. -/
noncomputable def dyadicBoundaryPoint
    (T : NNReal) (n : ℕ) : NNReal :=
  dyadicPartitionSequence n
    (partitionBoundIndex dyadicPartitionSequence n T - 1)

/-- The dyadic boundary point converges to the terminal time `T`. -/
lemma tendsto_dyadicBoundaryPoint
    (T : NNReal) :
    Tendsto (fun n ↦ dyadicBoundaryPoint T n) atTop (nhds T) := by
  refine EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(tendsto_order.1 tendsto_partitionMesh_dyadicPartitionSequence).2 ε hε]
    with n hn
  apply lt_of_le_of_lt _ hn
  rcases Nat.eq_zero_or_pos (partitionBoundIndex dyadicPartitionSequence n T) with hidx | hidx
  · have hT : T = 0 := le_antisymm
      (by simpa [hidx, dyadicPartitionSequence] using
        le_partitionBoundIndex_time dyadicPartitionSequence n T) bot_le
    simp [dyadicBoundaryPoint, hT, dyadicPartitionBoundIndex_zero, dyadicPartitionSequence]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hidx.ne'
    have hk_lt : k < partitionBoundIndex dyadicPartitionSequence n T := by
      simp [hk]
    have hleft : dyadicPartitionSequence n k ≤ T :=
      ((lt_partitionBoundIndex_iff dyadicPartitionSequence n k T).mp hk_lt).le
    have hright : T ≤ dyadicPartitionSequence n (k + 1) := by
      simpa only [hk, Nat.succ_eq_add_one] using
        le_partitionBoundIndex_time dyadicPartitionSequence n T
    have hboundary : dyadicBoundaryPoint T n = dyadicPartitionSequence n k := by
      simp [dyadicBoundaryPoint, hk]
    rw [hboundary, partitionMesh_dyadicPartitionSequence, ← dyadicPartitionSequence_succGap n k]
    simpa only [edist_nndist, NNReal.nndist_eq, tsub_eq_zero_of_le hleft,
      tsub_eq_zero_of_le (hleft.trans hright), zero_max, ENNReal.coe_le_coe] using
      tsub_le_tsub_right hright (dyadicPartitionSequence n k)

/-- The dyadic row of level `n`, clipped at the terminal time `T`. -/
def clippedDyadicPoint (T : NNReal) (n k : ℕ) : NNReal :=
  min T (dyadicPartitionSequence n k)

/-- The rounded-up dyadic index of `x` at mesh level `n`. -/
def dyadicCeilIndex (n : ℕ) (x : NNReal) : ℕ :=
  Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n)

/-- The first point in the level `n` dyadic row to reach `T` has index
`⌈(T : ℝ) * 2^n⌉₊`. -/
theorem partitionBoundIndex_dyadic_eq_ceil (n : ℕ) (T : NNReal) :
    partitionBoundIndex dyadicPartitionSequence n T = dyadicCeilIndex n T := by
  unfold dyadicCeilIndex
  apply le_antisymm
  · have hpow : 0 < (2 : ℝ) ^ n := by positivity
    have hdiv : (T : ℝ) ≤ (Nat.ceil ((T : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n :=
      (le_div_iff₀ hpow).2 (Nat.le_ceil _)
    apply Nat.find_min' (exists_partition_index_le_time dyadicPartitionSequence n T)
    rw [dyadicPartitionSequence]
    exact_mod_cast hdiv
  · have hle := le_partitionBoundIndex_time dyadicPartitionSequence n T
    rw [dyadicPartitionSequence] at hle
    have hpow : 0 < (2 : NNReal) ^ n := by positivity
    exact Nat.ceil_le.mpr (by exact_mod_cast (le_div_iff₀ hpow).mp hle)

/-- The rounded-up clipped dyadic sample point attached to `x` at level
`n`. -/
def clippedDyadicCeilPoint (T : NNReal) (n : ℕ) (x : NNReal) : NNReal :=
  clippedDyadicPoint T n (dyadicCeilIndex n x)

/-- Clipping is compatible with passing from a dyadic point to the same
point viewed in the next refined row. -/
lemma clippedDyadicPoint_refine_even (T : NNReal) (n k : ℕ) :
    clippedDyadicPoint T n k = clippedDyadicPoint T (n + 1) (2 * k) := by
  unfold clippedDyadicPoint
  congr 1
  symm
  rw [dyadicPartitionSequence, dyadicPartitionSequence, Nat.cast_mul, Nat.cast_ofNat,
    pow_succ, mul_comm ((2 : NNReal) ^ n), mul_div_mul_left _ _ (by norm_num)]

/-- Once the dyadic index has crossed the truncation threshold, the
clipped dyadic row stays at the terminal time `T`. -/
lemma clippedDyadicPoint_eq_time_of_le_ceil
    (T : NNReal) (n k : ℕ) (hk : dyadicCeilIndex n T ≤ k) :
    clippedDyadicPoint T n k = T := by
  apply min_eq_left
  have hk_real : (dyadicCeilIndex n T : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  have hceil : (T : ℝ) * (2 : ℝ) ^ n ≤ (k : ℝ) := by
    exact le_trans (Nat.le_ceil ((T : ℝ) * (2 : ℝ) ^ n)) hk_real
  rw [dyadicPartitionSequence]
  have hpow : 0 < (2 : ℝ) ^ n := by
    positivity
  have hk' : (T : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := by
    exact (le_div_iff₀ hpow).2 hceil
  exact_mod_cast hk'

/-- The clipped dyadic row is monotone in the mesh index. -/
lemma clippedDyadicPoint_monotone (T : NNReal) (n : ℕ) :
    Monotone (clippedDyadicPoint T n) := by
  intro a b hab
  exact min_le_min le_rfl ((dyadicPartitionSequence_isAdmissible.strictMono n).monotone hab)

/-- Every clipped dyadic point lies in the interval `Set.Icc 0 T`. -/
lemma clippedDyadicPoint_mem_Icc (T : NNReal) (n k : ℕ) :
    clippedDyadicPoint T n k ∈ Set.Icc 0 T := by
  exact ⟨bot_le, min_le_left _ _⟩

/-- The refined dyadic truncation index is bounded by twice the coarse
truncation index. -/
lemma dyadicCeilIndex_succ_le_double (T : NNReal) (n : ℕ) :
    dyadicCeilIndex (n + 1) T ≤ 2 * dyadicCeilIndex n T := by
  have hsplit :
      (T : ℝ) * (2 : ℝ) ^ (n + 1) =
        ((T : ℝ) * (2 : ℝ) ^ n) + ((T : ℝ) * (2 : ℝ) ^ n) := by
    rw [pow_succ]
    ring
  unfold dyadicCeilIndex
  rw [hsplit]
  simpa [two_mul] using Nat.ceil_add_le ((T : ℝ) * (2 : ℝ) ^ n) ((T : ℝ) * (2 : ℝ) ^ n)

/-- The rounded-up dyadic index is monotone in the time being sampled. -/
lemma dyadicCeilIndex_monotone (n : ℕ) :
    Monotone (dyadicCeilIndex n) := by
  -- Proof comment: `Nat.ceil` preserves order, and multiplying by the fixed positive dyadic factor
  -- keeps the time variable monotone.
  intro x y hxy
  apply Nat.ceil_mono
  gcongr

/-- The rounded-up dyadic index of a point in `Set.Icc 0 T` stays inside
the active truncated dyadic row. -/
lemma dyadicCeilIndex_le_of_mem_Icc (T : NNReal) (n : ℕ) {x : NNReal}
    (hx : x ∈ Set.Icc 0 T) :
    dyadicCeilIndex n x ≤ dyadicCeilIndex n T := by
  -- Proof comment: once `x ≤ T`, the same monotonicity for `Nat.ceil` bounds the rounded-up index
  -- by the rounded-up terminal index.
  exact dyadicCeilIndex_monotone n hx.2

/-- For `x ∈ Set.Icc 0 T`, the rounded-up sample on the clipped dyadic row is at least `x`. -/
lemma le_clippedDyadicCeilPoint (T : NNReal) (n : ℕ) {x : NNReal}
    (hx : x ∈ Set.Icc 0 T) :
    x ≤ clippedDyadicCeilPoint T n x := by
  -- Proof comment: the dyadic ceiling produces a sample time at or to the right of `x`, and the
  -- final truncation by `T` does not change that because `x ≤ T`.
  dsimp [clippedDyadicCeilPoint, clippedDyadicPoint, dyadicCeilIndex]
  apply le_min hx.2
  have hpow : 0 < (2 : ℝ) ^ n := by
    positivity
  have hceil : (x : ℝ) * (2 : ℝ) ^ n ≤ Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) := Nat.le_ceil _
  have hdiv : (x : ℝ) ≤ (Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n := by
    exact (le_div_iff₀ hpow).2 hceil
  rw [dyadicPartitionSequence]
  exact (NNReal.coe_le_coe).mp <| by
    simpa [NNReal.coe_div, NNReal.coe_pow, hpow.ne'] using hdiv

/-- Rounding `x` up to the clipped dyadic row overshoots by at most one
dyadic mesh. -/
lemma clippedDyadicCeilPoint_le_add_mesh (T : NNReal) (n : ℕ) {x : NNReal} :
    clippedDyadicCeilPoint T n x ≤ x + ((2 : NNReal)⁻¹) ^ n := by
  -- Proof comment: the ceiling index differs from `x * 2^n` by less than `1`, so dividing by
  -- `2^n` bounds the overshoot by one mesh interval.
  dsimp [clippedDyadicCeilPoint, clippedDyadicPoint, dyadicCeilIndex]
  refine le_trans (min_le_right _ _) ?_
  have hpow : 0 < (2 : ℝ) ^ n := by
    positivity
  have hxnonneg : 0 ≤ (x : ℝ) * (2 : ℝ) ^ n := by
    positivity
  have hceil : (Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) : ℝ) < (x : ℝ) * (2 : ℝ) ^ n + 1 :=
    Nat.ceil_lt_add_one hxnonneg
  have hdiv : (Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤
      (x : ℝ) + ((2 : ℝ) ^ n)⁻¹ := by
    have hlt :
        (Nat.ceil ((x : ℝ) * (2 : ℝ) ^ n) : ℝ) <
          (((x : ℝ) + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n) := by
      simpa [mul_add, add_mul, div_eq_mul_inv, hpow.ne', mul_assoc, inv_mul_cancel₀] using hceil
    exact (div_le_iff₀ hpow).2 hlt.le
  have hmesh : (((2 : NNReal)⁻¹) ^ n : NNReal) = (1 : NNReal) / (2 : NNReal) ^ n := by
    simp [div_eq_mul_inv]
  rw [dyadicPartitionSequence, hmesh]
  exact (NNReal.coe_le_coe).mp <| by
    simpa [NNReal.coe_div, NNReal.coe_pow, hpow.ne', div_eq_mul_inv] using hdiv

/-- The rounded-up clipped dyadic sample points converge to the
original point from above on `Set.Icc 0 T`. -/
lemma tendsto_clippedDyadicCeilPoint (T : NNReal) {x : NNReal} (hx : x ∈ Set.Icc 0 T) :
    Tendsto (fun n ↦ clippedDyadicCeilPoint T n x) atTop (nhds x) := by
  -- Proof comment: the rounded-up samples are squeezed between the constant sequence `x` and the
  -- one-mesh overshoot `x + 2^{-n}`.
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : NNReal)⁻¹) ^ n) atTop (nhds 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n ↦ clippedDyadicCeilPoint T n x)
    (g := fun _ : ℕ ↦ x)
    (h := fun n ↦ x + ((2 : NNReal)⁻¹) ^ n)
    tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hpow)
    (Filter.Eventually.of_forall fun n ↦ le_clippedDyadicCeilPoint T n hx)
    (Filter.Eventually.of_forall fun n ↦ clippedDyadicCeilPoint_le_add_mesh T n)

/-- A dyadic grid point whose index precedes the first one reaching `T` belongs to `[0, T]`. -/
lemma dyadicPoint_mem_Icc_of_lt_boundIndex
    (n k : ℕ) (T : NNReal)
    (hk : k < partitionBoundIndex dyadicPartitionSequence n T) :
    dyadicPartitionSequence n k ∈ Set.Icc 0 T := by
  -- Proof comment: the dyadic row starts at `0`, and every active point lies strictly before `T`.
  constructor
  · exact bot_le
  · exact ((lt_partitionBoundIndex_iff dyadicPartitionSequence n k T).mp hk).le

/-- The extended distance from an active dyadic grid point to its successor clipped at `T`
is at most the mesh of the dyadic row. -/
lemma edist_dyadicPoint_clippedNext_le_mesh
    (n k : ℕ) (T : NNReal)
    (hk : k < partitionBoundIndex dyadicPartitionSequence n T) :
    edist (dyadicPartitionSequence n k)
        (partitionNextPointUpTo dyadicPartitionSequence n k T) ≤
      partitionMesh dyadicPartitionSequence n := by
  let P := dyadicPartitionSequence
  have hleft : P n k ≤ partitionNextPointUpTo P n k T := by
    rw [partitionNextPointUpTo]
    refine le_min ?_ ?_
    · exact le_of_lt ((instStrictMono_of_isAdmissiblePartitionSequence P n)
        (Nat.lt_succ_self k))
    · exact ((lt_partitionBoundIndex_iff dyadicPartitionSequence n k T).mp hk).le
  have hright : partitionNextPointUpTo P n k T ≤ P n (k + 1) := by
    -- Proof comment: truncation by `min T` can only move the successor point to the left.
    rw [partitionNextPointUpTo]
    exact min_le_left _ _
  have hdist :
      edist (P n k) (partitionNextPointUpTo P n k T) ≤ edist (P n k) (P n (k + 1)) := by
    have hsucc : P n k < P n (k + 1) := by
      exact (instStrictMono_of_isAdmissiblePartitionSequence P n) (Nat.lt_succ_self k)
    rw [edist_nndist, edist_nndist, NNReal.nndist_eq, NNReal.nndist_eq,
      tsub_eq_zero_of_le hleft, tsub_eq_zero_of_le (le_of_lt hsucc), max_eq_right, max_eq_right]
    · exact_mod_cast tsub_le_tsub_right hright _
    · simp
    · simp
  calc
    edist (P n k) (partitionNextPointUpTo P n k T) ≤ edist (P n k) (P n (k + 1)) := hdist
    _ ≤ partitionMesh P n := by
      rw [partitionMesh]
      exact le_iSup (fun j ↦ edist (P n j) (P n (j + 1))) k

/-- If the horizon is itself a dyadic partition point, then the dyadic
truncation index is exactly that point's index. -/
lemma partitionBoundIndex_eq_of_dyadicPartitionPoint
    (n k : ℕ) :
    partitionBoundIndex dyadicPartitionSequence n
        (dyadicPartitionSequence n k) = k := by
  have hstrict : StrictMono (dyadicPartitionSequence n) :=
    dyadicPartitionSequence_isAdmissible.strictMono n
  apply Nat.le_antisymm
  · -- Proof comment: the `k`-th dyadic partition point already reaches the horizon.
    simpa [partitionBoundIndex] using
      (Nat.find_min'
        (exists_partition_index_le_time dyadicPartitionSequence n
          (dyadicPartitionSequence n k))
        (show
          dyadicPartitionSequence n k ≤
            dyadicPartitionSequence n k from le_rfl))
  · -- Proof comment: every smaller index stays strictly before the `k`-th dyadic partition point.
    exact Nat.le_of_not_gt fun hklt ↦
      (not_lt_of_ge
        (le_partitionBoundIndex_time dyadicPartitionSequence n
          (dyadicPartitionSequence n k)))
        (hstrict hklt)

/-- A coarse dyadic endpoint reappears in every finer dyadic row at the
explicit refinement index `2 ^ (n - m) * i`. -/
lemma dyadicRefinementIndex_spec
    (m i n : ℕ) (hmn : m ≤ n) :
    dyadicPartitionSequence n (2 ^ (n - m) * i) =
      dyadicPartitionSequence m i := by
  induction hmn with
  | refl =>
      -- Proof comment: on the same dyadic row, the refinement index is the original index.
      simp
  | @step n hmn ih =>
      have hindex :
          2 ^ ((n + 1) - m) * i = 2 * (2 ^ (n - m) * i) := by
        simp [Nat.succ_sub hmn, pow_succ, Nat.mul_left_comm, Nat.mul_comm]
      have hstep :
          dyadicPartitionSequence (n + 1)
              (2 * (2 ^ (n - m) * i)) =
            dyadicPartitionSequence n (2 ^ (n - m) * i) := by
        rw [dyadicPartitionSequence, dyadicPartitionSequence]
        rw [pow_succ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
        calc
          ((2 : NNReal) * ↑(2 ^ (n - m) * i)) * ((2 : NNReal)⁻¹ * ((2 : NNReal) ^ n)⁻¹)
              = ↑(2 ^ (n - m) * i) *
                  ((2 : NNReal) * (2 : NNReal)⁻¹ * ((2 : NNReal) ^ n)⁻¹) := by
                    ac_rfl
          _ = ↑(2 ^ (n - m) * i) * ((2 : NNReal) ^ n)⁻¹ := by
                simp
          _ = ↑(2 ^ (n - m) * i) / (2 : NNReal) ^ n := by
                rw [div_eq_mul_inv]
      -- Proof comment: each refinement step doubles the index while preserving the endpoint.
      rw [hindex]
      exact hstep.trans ih

/-- After reindexing a coarse dyadic endpoint into a finer row, the next
clipped successor still lies within one dyadic mesh width of that coarse endpoint. -/
lemma edist_coarseDyadicEndpoint_clippedNext_le_mesh
    (m i n : ℕ) (T : NNReal) (hmn : m ≤ n)
    (hiT : dyadicPartitionSequence m i < T) :
    edist (dyadicPartitionSequence m i)
        (partitionNextPointUpTo dyadicPartitionSequence n
          (2 ^ (n - m) * i) T) ≤
      partitionMesh dyadicPartitionSequence n := by
  let P := dyadicPartitionSequence
  let j := 2 ^ (n - m) * i
  have hjEq : P n j = P m i :=
    dyadicRefinementIndex_spec m i n hmn
  have hjT : P n j < T := by
    simpa [j, hjEq] using hiT
  have hjBound : j < partitionBoundIndex P n T :=
    (lt_partitionBoundIndex_iff dyadicPartitionSequence n j T).mpr hjT
  -- Proof comment: rewrite the coarse endpoint through its explicit refinement index and use the
  -- one-mesh control for a single dyadic partition point.
  simpa [P, j, hjEq] using
    edist_dyadicPoint_clippedNext_le_mesh n j T hjBound

/-- The terminal row index for a dyadic mesh of level `n` on `[0, T]` is
`⌈T⌉ · 2^n`. -/
def dyadicCutoff (T : NNReal) (n : ℕ) : ℕ :=
  Nat.ceil (T : ℝ) * 2 ^ n

/-- The right-dyadic index of `t ≤ T` is bounded by the terminal row index
`⌈T⌉ · 2^n`. -/
lemma dyadicCeilIndex_le_cutoff {t T : NNReal} (htT : t ≤ T) (n : ℕ) :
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

/-- The clipped dyadic row point at the cutoff equals the terminal time `T`. -/
lemma clippedDyadicPoint_cutoff (T : NNReal) (n : ℕ) :
    clippedDyadicPoint T n (dyadicCutoff T n) = T := by
  exact clippedDyadicPoint_eq_time_of_le_ceil T n _ (dyadicCeilIndex_le_cutoff le_rfl n)

/-- A clipped dyadic row point at level `m` is preserved at level `m + r` when
its index is multiplied by `2^r`. -/
lemma clippedDyadicPoint_refine
    (T : NNReal) (m r k : ℕ) :
    clippedDyadicPoint T (m + r) (k * 2 ^ r) = clippedDyadicPoint T m k := by
  induction r generalizing k with
  | zero =>
      -- Proof comment: no refinement means no change in the row or the index.
      simp
  | succ r ihr =>
      -- Proof comment: peel off one refinement step, rewrite the rescaled index as an even
      -- index, and then invoke the one-step compatibility lemma.
      calc
        clippedDyadicPoint T (m + r.succ) (k * 2 ^ r.succ)
            = clippedDyadicPoint T ((m + r) + 1) (2 * (k * 2 ^ r)) := by
                have hk :
                    k * 2 ^ r.succ = 2 * (k * 2 ^ r) := by
                  simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm]
                rw [hk, Nat.add_succ]
        _ = clippedDyadicPoint T (m + r) (k * 2 ^ r) := by
              exact (clippedDyadicPoint_refine_even T (m + r) (k * 2 ^ r)).symm
        _ = clippedDyadicPoint T m k := ihr k

/-- Every clipped right-dyadic approximation belongs to `[0, T]`. -/
lemma clippedDyadicCeilPoint_mem_Icc (T : NNReal) (n : ℕ) (t : NNReal) :
    clippedDyadicCeilPoint T n t ∈ Set.Icc 0 T :=
  clippedDyadicPoint_mem_Icc T n (dyadicCeilIndex n t)

/-- A clipped right-dyadic approximation is the minimum of the horizon
and the scalar right-dyadic approximation. -/
lemma clippedDyadicCeilPoint_eq_min (T : NNReal) (n : ℕ) (t : NNReal) :
    clippedDyadicCeilPoint T n t = min T (NNReal.dyadicRightApprox t n) :=
  rfl

/-- For `t ≤ T`, the clipped right-dyadic sample of `t` at level `m ≤ N`
occurs on row `N` at the index obtained by scaling the coarse index by `2^(N - m)`.
This index is at most the cutoff of row `N`. -/
lemma clippedDyadicCeilPoint_embed
    {t T : NNReal} (htT : t ≤ T) {m N : ℕ} (hmN : m ≤ N) :
    let k := dyadicCeilIndex m t * 2 ^ (N - m)
    k ≤ dyadicCutoff T N ∧
      clippedDyadicPoint T N k = clippedDyadicCeilPoint T m t := by
  let j : ℕ := dyadicCeilIndex m t
  let k : ℕ := j * 2 ^ (N - m)
  have hj_le : j ≤ dyadicCutoff T m := by
    -- Proof comment: the coarse right-dyadic approximant index already lies below the clipped row
    -- cutoff on the finite horizon.
    exact dyadicCeilIndex_le_cutoff htT m
  have hk_le : k ≤ dyadicCutoff T N := by
    have hk_le' : j * 2 ^ (N - m) ≤ dyadicCutoff T m * 2 ^ (N - m) :=
      Nat.mul_le_mul_right (2 ^ (N - m)) hj_le
    have hcutoff_refine :
        dyadicCutoff T m * 2 ^ (N - m) = dyadicCutoff T N := by
      unfold dyadicCutoff
      calc
        Nat.ceil ↑T * 2 ^ m * 2 ^ (N - m)
            = Nat.ceil ↑T * (2 ^ m * 2 ^ (N - m)) := by rw [Nat.mul_assoc]
        _ = Nat.ceil ↑T * 2 ^ (m + (N - m)) := by rw [← pow_add]
        _ = Nat.ceil ↑T * 2 ^ N := by rw [Nat.add_sub_of_le hmN]
    exact hk_le'.trans_eq hcutoff_refine
  have hk_eq : clippedDyadicPoint T N k = clippedDyadicCeilPoint T m t := by
    -- Proof comment: the fine-row sample at the rescaled index collapses back to the coarse
    -- clipped approximant via the refinement lemma.
    calc
      clippedDyadicPoint T N k = clippedDyadicPoint T m j := by
        simpa only [k, Nat.add_sub_of_le hmN] using clippedDyadicPoint_refine T m (N - m) j
      _ = clippedDyadicCeilPoint T m t := by
        rfl
  exact ⟨hk_le, hk_eq⟩

/-- Two successive clipped dyadic row points are separated by at most one mesh
length `2^{-n}`, at every row index. -/
lemma dist_clippedDyadicPoint_succ_le_mesh (T : NNReal) (n k : ℕ) :
    dist (clippedDyadicPoint T n (k + 1)) (clippedDyadicPoint T n k) ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
  have hmin :
      |min (T : ℝ) ((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
          min (T : ℝ) ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)| ≤
        |((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
          ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)| := by
    calc
      |min (T : ℝ) ((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
          min (T : ℝ) ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)|
          ≤ max
              |(T : ℝ) - (T : ℝ)|
              |((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
                ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)| := by
              simpa using
                abs_min_sub_min_le_max
                  (T : ℝ)
                  ((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)
                  (T : ℝ)
                  ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)
      _ = |((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
            ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ)| := by
            simp
  have hraw_eq :
      ((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
          ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) =
        (1 : ℝ) / (2 : ℝ) ^ n := by
    push_cast
    ring
  have hraw_nonneg :
      0 ≤
        ((((k + 1 : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) -
          ((((k : ℕ) : NNReal) / (2 : NNReal) ^ n : NNReal) : ℝ) := by
    rw [hraw_eq]
    positivity
  -- Proof comment: clipping by `min T` is 1-Lipschitz, so the row increment cannot exceed the
  -- mesh size of the unclipped dyadic grid.
  rw [NNReal.dist_eq]
  simp only [clippedDyadicPoint, dyadicPartitionSequence, NNReal.coe_min]
  exact (hmin.trans_eq <| by rw [abs_of_nonneg hraw_nonneg, hraw_eq])

/-- The rounded-up dyadic index at level `n + 1` is either twice the index at
level `n` or its immediate predecessor. -/
lemma dyadicCeilIndex_refine_bounds (t : NNReal) (n : ℕ) :
    dyadicCeilIndex (n + 1) t ≤ 2 * dyadicCeilIndex n t ∧
      2 * dyadicCeilIndex n t ≤ dyadicCeilIndex (n + 1) t + 1 := by
  refine ⟨dyadicCeilIndex_succ_le_double t n, ?_⟩
  unfold dyadicCeilIndex
  let x : ℝ := (t : ℝ) * (2 : ℝ) ^ n
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hrefine :
      ((t : ℝ) * (2 : ℝ) ^ (n + 1)) = 2 * x := by
    -- Proof comment: the refined dyadic scale is just the coarse scale multiplied by `2`.
    dsimp [x]
    rw [pow_succ]
    ring
  -- Proof comment: the strict upper bound `⌈x⌉ < x + 1` implies
  -- `2⌈x⌉ < ⌈2x⌉ + 2`, which is the same as `2⌈x⌉ ≤ ⌈2x⌉ + 1` for naturals.
  rw [hrefine]
  have hceil_lt : ((Nat.ceil x : ℝ)) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have hdouble_lt :
      (2 * (Nat.ceil x : ℝ)) < (Nat.ceil (2 * x) : ℝ) + 2 := by
    have hleft : (2 * (Nat.ceil x : ℝ)) < 2 * x + 2 := by
      linarith
    have hright : 2 * x + 2 ≤ (Nat.ceil (2 * x) : ℝ) + 2 :=
      add_le_add_left (Nat.le_ceil (2 * x)) 2
    exact lt_of_lt_of_le hleft hright
  have hdouble_nat : 2 * Nat.ceil x < Nat.ceil (2 * x) + 2 := by
    exact_mod_cast hdouble_lt
  have hsucc : 2 * Nat.ceil x < (Nat.ceil (2 * x) + 1).succ := by
    exact hdouble_nat
  exact Nat.lt_succ_iff.mp hsucc

/-- For ordered times separated by at most one mesh length, their rounded-up
dyadic indices at that level differ by at most one. -/
lemma dyadicCeilIndex_le_succ_of_dist_le
    {s t : NNReal} {n : ℕ}
    (hst : s ≤ t)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n) :
    dyadicCeilIndex n t ≤ dyadicCeilIndex n s + 1 := by
  unfold dyadicCeilIndex
  have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := by
    positivity
  have hst_real : (s : ℝ) ≤ t := by
    exact_mod_cast hst
  have hdist_eq : dist s t = (t : ℝ) - s := by
    rw [NNReal.dist_eq, abs_of_nonpos]
    · ring
    · exact sub_nonpos.mpr hst_real
  have hsub_le : (t : ℝ) - s ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    simpa [hdist_eq] using hclose
  have hmul_le : (t : ℝ) * (2 : ℝ) ^ n ≤ (s : ℝ) * (2 : ℝ) ^ n + 1 := by
    have hscaled := mul_le_mul_of_nonneg_right hsub_le hpow_nonneg
    have hpow_pos : 0 < (2 : ℝ) ^ n := by
      positivity
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := hpow_pos.ne'
    have hunit : ((1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by
      field_simp [hpow_ne]
    have hscaled' : ((t : ℝ) - s) * (2 : ℝ) ^ n ≤ 1 := by
      simpa [hunit] using hscaled
    nlinarith
  -- Proof comment: after scaling by `2^n`, a one-mesh time gap becomes a difference of at most
  -- `1`, so the ceiling indices can differ by at most one.
  have hs_nonneg : 0 ≤ (s : ℝ) * (2 : ℝ) ^ n := by
    positivity
  exact le_trans (Nat.ceil_mono hmul_le) <|
    by simpa using (Nat.ceil_add_natCast hs_nonneg 1).le

end TimePartition

/-- The predecessor dyadic partition point lies in `[0,T]`. -/
lemma dyadicPartitionPredecessorPoint_le_time
    (n : ℕ) (T : NNReal) :
    TimePartition.dyadicBoundaryPoint T n ≤ T := by
  rcases Nat.eq_zero_or_pos (partitionBoundIndex TimePartition.dyadicPartitionSequence n T) with
    hidx | hidx
  · -- Proof comment: if the truncation index is `0`, admissibility forces `T = 0`, so the
    -- predecessor point is the initial point.
    have hT0 : T = 0 := by
      have hle0 : T ≤ TimePartition.dyadicPartitionSequence n 0 := by
        simpa [hidx] using
          le_partitionBoundIndex_time TimePartition.dyadicPartitionSequence n T
      have hle0' : T ≤ 0 := by
        simpa [TimePartition.dyadicPartitionSequence] using hle0
      exact le_antisymm hle0' bot_le
    have hidx0 : partitionBoundIndex TimePartition.dyadicPartitionSequence n 0 = 0 := by
      simpa [hT0] using hidx
    simp [TimePartition.dyadicBoundaryPoint, hidx0, hT0, TimePartition.dyadicPartitionSequence]
  · -- Proof comment: otherwise the predecessor is exactly the partition point just before the
    -- first dyadic endpoint that reaches `T`.
    obtain ⟨k, hk⟩ :
        ∃ k : ℕ, partitionBoundIndex TimePartition.dyadicPartitionSequence n T = k + 1 :=
      ⟨partitionBoundIndex TimePartition.dyadicPartitionSequence n T - 1,
        (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt : k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hk_time : TimePartition.dyadicPartitionSequence n k < T :=
      (lt_partitionBoundIndex_iff TimePartition.dyadicPartitionSequence n _ _).mp hk_lt
    have hpred : TimePartition.dyadicBoundaryPoint T n = TimePartition.dyadicPartitionSequence n k := by
      simp [TimePartition.dyadicBoundaryPoint, hk]
    simpa [hpred] using le_of_lt hk_time

/-- The predecessor dyadic partition point lies within one dyadic mesh
width of the horizon. -/
lemma dyadicPartitionPredecessorPointWithinMesh
    (n : ℕ) (T : NNReal) :
    edist (TimePartition.dyadicBoundaryPoint T n) T ≤
      partitionMesh TimePartition.dyadicPartitionSequence n := by
  rcases Nat.eq_zero_or_pos (partitionBoundIndex TimePartition.dyadicPartitionSequence n T) with
    hidx | hidx
  · -- Proof comment: if the truncation index is `0`, then `T = 0`, so the distance vanishes.
    have hT0 : T = 0 := by
      have hle0 : T ≤ TimePartition.dyadicPartitionSequence n 0 := by
        simpa [hidx] using
          le_partitionBoundIndex_time TimePartition.dyadicPartitionSequence n T
      have hle0' : T ≤ 0 := by
        simpa [TimePartition.dyadicPartitionSequence] using hle0
      exact le_antisymm hle0' bot_le
    have hidx0 : partitionBoundIndex TimePartition.dyadicPartitionSequence n 0 = 0 := by
      simpa [hT0] using hidx
    simp [TimePartition.dyadicBoundaryPoint, hidx0, hT0, TimePartition.dyadicPartitionSequence]
  · -- Proof comment: identify the predecessor with the dyadic endpoint just before the first
    -- endpoint beyond `T`, so the one-mesh interval estimate applies directly.
    obtain ⟨k, hk⟩ :
        ∃ k : ℕ, partitionBoundIndex TimePartition.dyadicPartitionSequence n T = k + 1 :=
      ⟨partitionBoundIndex TimePartition.dyadicPartitionSequence n T - 1,
        (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt : k < partitionBoundIndex TimePartition.dyadicPartitionSequence n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hT_le_next : T ≤ TimePartition.dyadicPartitionSequence n (k + 1) := by
      simpa [hk] using
        le_partitionBoundIndex_time TimePartition.dyadicPartitionSequence n T
    have hpred : TimePartition.dyadicBoundaryPoint T n = TimePartition.dyadicPartitionSequence n k := by
      simp [TimePartition.dyadicBoundaryPoint, hk]
    have hnext :
        partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T = T := by
      rw [partitionNextPointUpTo, min_eq_right hT_le_next]
    simpa [hpred, hnext] using
      TimePartition.edist_dyadicPoint_clippedNext_le_mesh n k T hk_lt
