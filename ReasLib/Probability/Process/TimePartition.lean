module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field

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
