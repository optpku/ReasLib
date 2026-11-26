module

public import ReasLib.Probability.Process.TimePartition
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

end TimePartition
