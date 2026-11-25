module

public import ReasLib.Probability.Process.PartialSum
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

noncomputable section

/-- The event that one of the first `n` partial sums reaches `t`. -/
@[expose] def oneSidedHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) : Set Ω :=
  {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ partialSum X k ω}

/-- The event that one of the first `n` partial sums has absolute value
at least `t`. -/
@[expose] def absHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) : Set Ω :=
  {ω | ∃ k ∈ Finset.Icc 1 n, t ≤ |partialSum X k ω|}

namespace ProbabilityTheory

/-- The event that `k` is the first partial-sum index reaching `t`. -/
private def firstHitEvent (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j ∈ Finset.Icc 1 (k - 1), partialSum X j ω < t) ∧ t ≤ partialSum X k ω}

/-- The event that `k` is the first index whose partial sum has absolute
value at least `t`. -/
@[expose] def absFirstHitEvent (X : ℕ → Ω → ℝ) (t : ℝ) (k : ℕ) : Set Ω :=
  {ω | (∀ j ∈ Finset.Icc 1 (k - 1), |partialSum X j ω| < t) ∧ t ≤ |partialSum X k ω|}

/-- Every shorter partial sum is still centered. -/
private lemma partialSum_mean_zero (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    {n k : ℕ}
    (hk : k ≤ n) (hX_mean : ∀ i ∈ Finset.range n, P[X i] = 0)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) :
    P[partialSum X k] = 0 := by
  -- Restrict the hypotheses from `range n` to `range k`.
  have h_mean : ∀ i ∈ Finset.range k, P[X i] = 0 := by
    intro i hi
    exact hX_mean i <| Finset.mem_range.mpr <| lt_of_lt_of_le (Finset.mem_range.mp hi) hk
  have h_int : ∀ i ∈ Finset.range k, Integrable (X i) P := by
    intro i hi
    exact
      (hX_memLp i <| Finset.mem_range.mpr <| lt_of_lt_of_le (Finset.mem_range.mp hi) hk).integrable
        (by norm_num)
  -- Expand the expectation of the finite sum and use the centered summands.
  change ∫ ω, (∑ i ∈ Finset.range k, X i ω) ∂P = 0
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_zero]
    intro i hi
    exact h_mean i hi
  · intro i hi
    exact h_int i hi

/-- Each initial partial sum stays in `L²` once the first `n` summands
are in `L²`. -/
private lemma partialSum_memLp_two (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    {n k : ℕ}
    (hk : k ≤ n) (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) :
    MemLp (partialSum X k) 2 P := by
  -- Restrict the `L²` hypotheses from `range n` to the shorter prefix `range k`.
  rw [show partialSum X k = (fun ω ↦ ∑ i ∈ Finset.range k, X i ω) by rfl]
  refine memLp_finsetSum (Finset.range k) ?_
  intro i hi
  exact hX_memLp i <| Finset.mem_range.mpr <| lt_of_lt_of_le (Finset.mem_range.mp hi) hk

/-- Two different first-hit layers cannot occur simultaneously. -/
private lemma firstHitEvent_disjoint (X : ℕ → Ω → ℝ) {n k l : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hl : l ∈ Finset.Icc 1 n) (hkl : k ≠ l) (t : ℝ) :
    Disjoint (firstHitEvent X t k) (firstHitEvent X t l) := by
  rw [Set.disjoint_iff]
  intro ω hω
  rcases hω with ⟨hkω, hlω⟩
  rcases hkω with ⟨hkprev, hkge⟩
  rcases hlω with ⟨hlprev, hlge⟩
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · -- The later first-hit condition forces the earlier partial sum to stay below `t`.
    have hkIcc := Finset.mem_Icc.mp hk
    have hk_mem : k ∈ Finset.Icc 1 (l - 1) := by
      exact Finset.mem_Icc.mpr ⟨hkIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hkge (hlprev k hk_mem)
  · -- Swapping the roles of `k` and `l` gives the symmetric contradiction.
    have hlIcc := Finset.mem_Icc.mp hl
    have hl_mem : l ∈ Finset.Icc 1 (k - 1) := by
      exact Finset.mem_Icc.mpr ⟨hlIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hlge (hkprev l hl_mem)

/-- Every hit belongs to its least hitting layer. -/
private lemma exists_firstHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω)
    (hω : ω ∈ oneSidedHitEvent X n t) :
    ∃ k ∈ Finset.Icc 1 n, ω ∈ firstHitEvent X t k := by
  let p : ℕ → Prop := fun k ↦ k ∈ Finset.Icc 1 n ∧ t ≤ partialSum X k ω
  have hp : ∃ k, p k := hω
  refine ⟨Nat.find hp, (Nat.find_spec hp).1, ?_⟩
  refine ⟨?_, (Nat.find_spec hp).2⟩
  intro j hj
  by_contra hjge
  have hjIcc := Finset.mem_Icc.mp hj
  have hfindIcc := Finset.mem_Icc.mp (Nat.find_spec hp).1
  have hj_mem : j ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ⟨hjIcc.1, le_of_lt ?_⟩
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
      _ ≤ n := hfindIcc.2
  have hj_lt_find : j < Nat.find hp := by
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
  exact (Nat.find_min hp hj_lt_find) ⟨hj_mem, not_lt.mp hjge⟩

/-- Two different absolute first-hit layers are disjoint. -/
lemma absFirstHitEvent_disjoint (X : ℕ → Ω → ℝ) {n k l : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hl : l ∈ Finset.Icc 1 n) (hkl : k ≠ l) (t : ℝ) :
    Disjoint (absFirstHitEvent X t k) (absFirstHitEvent X t l) := by
  rw [Set.disjoint_iff]
  intro ω hω
  rcases hω with ⟨hkω, hlω⟩
  rcases hkω with ⟨hkprev, hkge⟩
  rcases hlω with ⟨hlprev, hlge⟩
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · -- The later absolute first-hit condition forces the earlier absolute value below `t`.
    have hkIcc := Finset.mem_Icc.mp hk
    have hk_mem : k ∈ Finset.Icc 1 (l - 1) := by
      exact Finset.mem_Icc.mpr ⟨hkIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hkge (hlprev k hk_mem)
  · -- Swapping the roles of `k` and `l` gives the symmetric contradiction.
    have hlIcc := Finset.mem_Icc.mp hl
    have hl_mem : l ∈ Finset.Icc 1 (k - 1) := by
      exact Finset.mem_Icc.mpr ⟨hlIcc.1, Nat.le_pred_of_lt hlt⟩
    exact not_lt_of_ge hlge (hkprev l hl_mem)

/-- Every absolute hit belongs to its least absolute first-hit layer. -/
lemma exists_absFirstHitEvent (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω)
    (hω : ω ∈ absHitEvent X n t) :
    ∃ k ∈ Finset.Icc 1 n, ω ∈ absFirstHitEvent X t k := by
  let p : ℕ → Prop := fun k ↦ k ∈ Finset.Icc 1 n ∧ t ≤ |partialSum X k ω|
  have hp : ∃ k, p k := hω
  refine ⟨Nat.find hp, (Nat.find_spec hp).1, ?_⟩
  refine ⟨?_, (Nat.find_spec hp).2⟩
  intro j hj
  by_contra hjge
  have hjIcc := Finset.mem_Icc.mp hj
  have hfindIcc := Finset.mem_Icc.mp (Nat.find_spec hp).1
  have hj_mem : j ∈ Finset.Icc 1 n := by
    refine Finset.mem_Icc.mpr ⟨hjIcc.1, le_of_lt ?_⟩
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
      _ ≤ n := hfindIcc.2
  have hj_lt_find : j < Nat.find hp := by
    calc
      j ≤ Nat.find hp - 1 := hjIcc.2
      _ < Nat.find hp := Nat.sub_lt (by linarith) (by omega)
  exact (Nat.find_min hp hj_lt_find) ⟨hj_mem, not_lt.mp hjge⟩

/-- The tuple-level prefix sum cut off at `j` inside a `k`-tuple. -/
private def prefixVec (k : ℕ) (z : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin k, (if (i : ℕ) < j then z i else 0)

-- Proof sketch: convert the `Fin k` sum to a sum over `range k`, then split that range at `j`.
/-- Evaluating the tuple-level prefix sum on the first `k` coordinates
recovers the original partial sum up to any `j ≤ k`. -/
private lemma prefixVec_eq_partialSum (X : ℕ → Ω → ℝ) {j k : ℕ} (hj : j ≤ k) (ω : Ω) :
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
private lemma measurable_prefixVec (k j : ℕ) :
    Measurable (fun z : Fin k → ℝ ↦ prefixVec k z j) := by
  -- Unfold the finite sum and use measurability of each coordinate projection.
  unfold prefixVec
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  by_cases hij : (i : ℕ) < j
  · simpa [hij] using measurable_pi_apply i
  · simp [hij]

/-- The tuple-space first-hit event for the one-sided threshold `t`. -/
private def firstHitPrefixSet (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  (⋂ j ∈ Finset.Icc 1 (k - 1), {z | prefixVec k z j < t}) ∩ {z | t ≤ prefixVec k z k}

/-- The tuple-space one-sided first-hit payload. -/
private def firstHitPrefixPayload (k : ℕ) (t c : ℝ) : (Fin k → ℝ) → ℝ :=
  Set.indicator (firstHitPrefixSet k t) (fun z ↦ prefixVec k z k + c)

/-- The tuple-space first-hit event for the absolute threshold `t`. -/
private def absFirstHitPrefixSet (k : ℕ) (t : ℝ) : Set (Fin k → ℝ) :=
  (⋂ j ∈ Finset.Icc 1 (k - 1), {z | |prefixVec k z j| < t}) ∩ {z | t ≤ |prefixVec k z k|}

/-- The tuple-space absolute first-hit payload. -/
private def absFirstHitPrefixPayload (k : ℕ) (t : ℝ) : (Fin k → ℝ) → ℝ :=
  Set.indicator (absFirstHitPrefixSet k t) (fun z ↦ prefixVec k z k)

/-- The one-sided tuple-space first-hit set is measurable. -/
private lemma measurableSet_firstHitPrefixSet (k : ℕ) (t : ℝ) :
    MeasurableSet (firstHitPrefixSet k t) := by
  -- The first-hit condition is a finite intersection of measurable threshold sets.
  have hprev :
      MeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {z : Fin k → ℝ | prefixVec k z j < t}) := by
    refine Finset.measurableSet_biInter (Finset.Icc 1 (k - 1)) fun j _ ↦ ?_
    exact measurableSet_lt (measurable_prefixVec k j) measurable_const
  have hlast : MeasurableSet {z : Fin k → ℝ | t ≤ prefixVec k z k} :=
    measurableSet_le measurable_const (measurable_prefixVec k k)
  simpa [firstHitPrefixSet] using hprev.inter hlast

/-- The absolute tuple-space first-hit set is measurable. -/
private lemma measurableSet_absFirstHitPrefixSet (k : ℕ) (t : ℝ) :
    MeasurableSet (absFirstHitPrefixSet k t) := by
  -- The absolute-value first-hit condition is also a finite intersection of measurable thresholds.
  have hprev :
      MeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {z : Fin k → ℝ | |prefixVec k z j| < t}) := by
    refine Finset.measurableSet_biInter (Finset.Icc 1 (k - 1)) fun j _ ↦ ?_
    have hAbs : Measurable (fun z ↦ |prefixVec k z j|) := by
      simpa only [Real.norm_eq_abs] using (measurable_prefixVec k j).norm
    exact measurableSet_lt hAbs measurable_const
  have hlast : MeasurableSet {z : Fin k → ℝ | t ≤ |prefixVec k z k|} := by
    have hAbs : Measurable (fun z ↦ |prefixVec k z k|) := by
      simpa only [Real.norm_eq_abs] using (measurable_prefixVec k k).norm
    exact measurableSet_le measurable_const hAbs
  simpa [absFirstHitPrefixSet] using hprev.inter hlast

/-- The tuple-space one-sided payload is measurable. -/
private lemma measurable_firstHitPrefixPayload (k : ℕ) (t c : ℝ) :
    Measurable (firstHitPrefixPayload k t c) := by
  -- Once the first-hit set is measurable, the indicator of the measurable payload stays measurable.
  exact Measurable.indicator ((measurable_prefixVec k k).add_const c)
    (measurableSet_firstHitPrefixSet k t)

/-- The tuple-space absolute payload is measurable. -/
private lemma measurable_absFirstHitPrefixPayload (k : ℕ) (t : ℝ) :
    Measurable (absFirstHitPrefixPayload k t) := by
  -- The same indicator measurability argument works for the absolute-value payload.
  exact Measurable.indicator (measurable_prefixVec k k)
    (measurableSet_absFirstHitPrefixSet k t)

/-- The concrete one-sided first-hit payload factors through the first `k`
coordinates. -/
private lemma first_hit_payload_comp (X : ℕ → Ω → ℝ) {k : ℕ} (_hk : 1 ≤ k) (t c : ℝ) (ω : Ω) :
    firstHitPrefixPayload k t c (fun i : Fin k ↦ X i ω) =
      Set.indicator (firstHitEvent X t k) (fun ω ↦ partialSum X k ω + c) ω := by
  -- Evaluate the tuple payload on the concrete prefix coordinates and rewrite each prefix sum.
  classical
  have hmem :
      (fun i : Fin k ↦ X i ω) ∈ firstHitPrefixSet k t ↔ ω ∈ firstHitEvent X t k := by
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hzj := Set.mem_iInter.1 (Set.mem_iInter.1 hz.1 j) hj
        simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hzj
      · simpa [firstHitPrefixSet, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hz.2
    · intro hω
      rcases hω with ⟨hprev, hkge⟩
      refine ⟨?_, ?_⟩
      · refine Set.mem_iInter.2 fun j ↦ Set.mem_iInter.2 fun hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hprev j hj
      · simpa [prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hkge
  by_cases hω : ω ∈ firstHitEvent X t k
  · -- On the first-hit layer, both indicators are active and the payloads agree.
    have hset : (fun i : Fin k ↦ X i ω) ∈ firstHitPrefixSet k t := hmem.mpr hω
    simp [firstHitPrefixPayload, hset, hω, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω]
  · -- Off the first-hit layer, both indicators vanish.
    have hset : (fun i : Fin k ↦ X i ω) ∉ firstHitPrefixSet k t := mt hmem.mp hω
    simp [firstHitPrefixPayload, hset, hω]

/-- The concrete absolute first-hit payload factors through the first `k`
coordinates. -/
private lemma abs_first_hit_payload_comp (X : ℕ → Ω → ℝ) {k : ℕ} (_hk : 1 ≤ k) (t : ℝ) (ω : Ω) :
    absFirstHitPrefixPayload k t (fun i : Fin k ↦ X i ω) =
      Set.indicator (absFirstHitEvent X t k) (fun ω ↦ partialSum X k ω) ω := by
  -- Evaluate the tuple payload on the concrete prefix coordinates and rewrite the absolute prefix
  -- sums to the original partial sums.
  classical
  have hmem :
      (fun i : Fin k ↦ X i ω) ∈ absFirstHitPrefixSet k t ↔ ω ∈ absFirstHitEvent X t k := by
    constructor
    · intro hz
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' := Finset.mem_Icc.mp hj
        have hzj := Set.mem_iInter.1 (Set.mem_iInter.1 hz.1 j) hj
        simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hzj
      · simpa [absFirstHitPrefixSet, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hz.2
    · intro hω
      rcases hω with ⟨hprev, hkge⟩
      refine ⟨?_, ?_⟩
      · refine Set.mem_iInter.2 fun j ↦ Set.mem_iInter.2 fun hj ↦ ?_
        have hj' := Finset.mem_Icc.mp hj
        simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hprev j hj
      · simpa [prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hkge
  by_cases hω : ω ∈ absFirstHitEvent X t k
  · -- On the absolute first-hit layer, both indicators are active and the payloads agree.
    have hset : (fun i : Fin k ↦ X i ω) ∈ absFirstHitPrefixSet k t := hmem.mpr hω
    simp [absFirstHitPrefixPayload, hset, hω, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω]
  · -- Off the absolute first-hit layer, both indicators vanish.
    have hset : (fun i : Fin k ↦ X i ω) ∉ absFirstHitPrefixSet k t := mt hmem.mp hω
    simp [absFirstHitPrefixPayload, hset, hω]

/-- The tuple-level future block sum. -/
private def futureVecSum (m : ℕ) (z : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, z i

-- Proof sketch: rewrite the future tuple as the `Ico k n` block and appeal to the tail-sum lemma.
/-- Summing the future `n - k` tuple coordinates gives the tail increment
`Sₙ - Sₖ`. -/
private lemma futureVecSum_eq_tail_increment (X : ℕ → Ω → ℝ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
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
private lemma measurable_futureVecSum (m : ℕ) :
    Measurable (fun z : Fin m → ℝ ↦ futureVecSum m z) := by
  -- Unfold the finite sum and use measurability of each coordinate projection.
  unfold futureVecSum
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  exact measurable_pi_apply i

/-- The filtered past/future block independence can be reindexed to the
raw `Fin k` / `Fin (n - k)` tuple coordinates used by the first-hit payloads. -/
private lemma prefix_tuple_indep_future_tuple (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n k : ℕ) (hk : k ≤ n) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P)
    {φ : (Fin k → ℝ) → ℝ} {ψ : (Fin (n - k) → ℝ) → ℝ}
    (hφ : AEMeasurable φ (P.map (fun ω ↦ fun i : Fin k ↦ X i ω)))
    (hψ : AEMeasurable ψ (P.map (fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω))) :
    IndepFun (fun ω ↦ φ (fun i : Fin k ↦ X i ω))
      (fun ω ↦ ψ (fun i : Fin (n - k) ↦ X (k + i) ω)) P := by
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
  have hPastCoord : AEMeasurable pastCoord P := by
    -- The filtered past tuple is a.e.-measurable coordinatewise.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    exact (hX_memLp i (by simp)).aemeasurable
  have hFutureCoord : AEMeasurable futureCoord P := by
    -- The filtered future tuple is a.e.-measurable coordinatewise.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    exact (hX_memLp i (by simp)).aemeasurable
  have hPastToPrefix : Measurable pastToPrefix := by
    -- Reindexing from the filtered past block to the raw `Fin k` tuple is coordinatewise
    -- evaluation at the matching past index.
    refine measurable_pi_lambda _ fun i ↦ ?_
    let idx : pastIdx := ⟨⟨i, lt_of_lt_of_le i.2 hk⟩, by
      simp [pastIdx, i.2]⟩
    simpa [pastToPrefix, idx] using
      (measurable_pi_apply idx : Measurable fun z : pastIdx → ℝ ↦ z idx)
  have hFutureToSuffix : Measurable futureToSuffix := by
    -- The same coordinatewise evaluation reindexes the filtered future block to `Fin (n - k)`.
    refine measurable_pi_lambda _ fun i ↦ ?_
    let idx : futureIdx := ⟨⟨k + i, by
      omega⟩, by
      simp [futureIdx]⟩
    simpa [futureToSuffix, idx] using
      (measurable_pi_apply idx : Measurable fun z : futureIdx → ℝ ↦ z idx)
  have hPrefixTuple : AEMeasurable (fun ω ↦ fun i : Fin k ↦ X i ω) P := by
    -- The raw prefix tuple is a.e.-measurable coordinatewise.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    exact (hX_memLp i (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hk))).aemeasurable
  have hFutureTuple : AEMeasurable (fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω) P := by
    -- The raw future tuple is a.e.-measurable coordinatewise after shifting by `k`.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    have hki : k + (i : ℕ) < n := by
      omega
    exact (hX_memLp (k + i) (Finset.mem_range.mpr hki)).aemeasurable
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
    have hbase := hX_indep.indepFun_finset₀ pastIdx futureIdx hdisj fun i ↦
      (hX_memLp i (by simp)).aemeasurable
    simpa [pastCoord, futureCoord] using hbase
  have hRawTuple :
      IndepFun (pastToPrefix ∘ pastCoord) (futureToSuffix ∘ futureCoord) P := by
    -- Compose the filtered tuple independence with the concrete reindexing maps.
    exact hFiltered.comp₀ hPastCoord hFutureCoord hPastToPrefix.aemeasurable
      hFutureToSuffix.aemeasurable
  have hRaw :
      IndepFun (fun ω ↦ fun i : Fin k ↦ X i ω)
        (fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω) P := by
    -- The reindexed filtered tuples are definitionally the raw prefix and future tuples.
    exact hRawTuple
  -- Apply the desired observables to the raw tuples.
  exact hRaw.comp₀ hPrefixTuple hFutureTuple hφ hψ

/-- The one-sided first-hit payload is orthogonal to the terminal
future increment on each first-hit layer. -/
private lemma first_hit_cross_term_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ i ∈ Finset.range n, P[X i] = 0)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (t c : ℝ) :
    P[fun ω ↦
      Set.indicator (firstHitEvent X t k) (fun ω ↦ partialSum X k ω + c) ω *
        (partialSum X n ω - partialSum X k ω)] = 0 := by
  let prefixTuple : Ω → Fin k → ℝ := fun ω i ↦ X i ω
  let futureTuple : Ω → Fin (n - k) → ℝ := fun ω i ↦ X (k + i) ω
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hPrefixTuple : AEMeasurable prefixTuple P := by
    -- The concrete prefix tuple is a.e.-measurable coordinatewise.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    exact (hX_memLp i (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hk_le))).aemeasurable
  have hFutureTuple : AEMeasurable futureTuple P := by
    -- The concrete future tuple is a.e.-measurable coordinatewise after the shift by `k`.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    have hki : k + (i : ℕ) < n := by
      omega
    exact (hX_memLp (k + i) (Finset.mem_range.mpr hki)).aemeasurable
  have hPayload :
      AEMeasurable (fun ω ↦ firstHitPrefixPayload k t c (prefixTuple ω)) P := by
    -- The first-hit payload is measurable on tuple space, hence a.e.-measurable after composing
    -- with the prefix tuple map.
    exact (measurable_firstHitPrefixPayload k t c).aemeasurable.comp_aemeasurable hPrefixTuple
  have hTail :
      AEMeasurable (fun ω ↦ futureVecSum (n - k) (futureTuple ω)) P := by
    -- The tail block sum is likewise measurable on tuple space and therefore a.e.-measurable.
    exact (measurable_futureVecSum (n - k)).aemeasurable.comp_aemeasurable hFutureTuple
  have hIndep :
      IndepFun (fun ω ↦ firstHitPrefixPayload k t c (prefixTuple ω))
        (fun ω ↦ futureVecSum (n - k) (futureTuple ω)) P := by
    -- The raw tuple independence bridge applies directly to the concrete first-hit payload and
    -- future block sum.
    exact prefix_tuple_indep_future_tuple P X n k hk_le hX_indep hX_memLp
      (measurable_firstHitPrefixPayload k t c).aemeasurable
      (measurable_futureVecSum (n - k)).aemeasurable
  have hTailZero : ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P = 0 := by
    have hnInt :
        Integrable (partialSum X n) P :=
      (partialSum_memLp_two P X (show n ≤ n by rfl) hX_memLp).integrable (by norm_num)
    have hkInt :
        Integrable (partialSum X k) P :=
      (partialSum_memLp_two P X hk_le hX_memLp).integrable (by norm_num)
    -- Rewrite the future block sum as the terminal increment and use that both partial sums are
    -- centered.
    calc
      ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P
        = ∫ ω, (partialSum X n ω - partialSum X k ω) ∂P := by
            refine integral_congr_ae ?_
            exact Filter.Eventually.of_forall (fun ω ↦ futureVecSum_eq_tail_increment X hk_le ω)
      _ = (∫ ω, partialSum X n ω ∂P) - ∫ ω, partialSum X k ω ∂P := by
            rw [integral_sub hnInt hkInt]
      _ = 0 := by
            rw [partialSum_mean_zero P X (show n ≤ n by rfl) hX_mean hX_memLp,
              partialSum_mean_zero P X hk_le hX_mean hX_memLp]
            ring
  have hRewrite :
      (fun ω ↦ firstHitPrefixPayload k t c (prefixTuple ω) * futureVecSum (n - k) (futureTuple ω))
        =ᵐ[P]
      (fun ω ↦
        Set.indicator (firstHitEvent X t k) (fun ω ↦ partialSum X k ω + c) ω *
          (partialSum X n ω - partialSum X k ω)) := by
    -- The tuple payload and future sum rewrite pointwise to the textbook first-hit layer and tail
    -- increment.
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp [prefixTuple, futureTuple, first_hit_payload_comp X hk_pos t c ω,
      futureVecSum_eq_tail_increment X hk_le ω]
  -- Independence kills the mixed term because the tail increment still has mean zero.
  calc
    ∫ ω,
      Set.indicator (firstHitEvent X t k) (fun ω ↦ partialSum X k ω + c) ω *
        (partialSum X n ω - partialSum X k ω) ∂P
      = ∫ ω, firstHitPrefixPayload k t c (prefixTuple ω) * futureVecSum (n - k) (futureTuple ω) ∂P := by
          symm
          exact integral_congr_ae hRewrite
    _ =
        (∫ ω, firstHitPrefixPayload k t c (prefixTuple ω) ∂P) *
          ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P := by
            exact hIndep.integral_mul_eq_mul_integral hPayload.aestronglyMeasurable
              hTail.aestronglyMeasurable
    _ = 0 := by
          rw [hTailZero, mul_zero]

/-- The absolute first-hit payload is orthogonal to the terminal future
increment on each absolute first-hit layer. -/
private lemma abs_first_hit_cross_term_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ i ∈ Finset.range n, P[X i] = 0)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (t : ℝ) :
    P[fun ω ↦
      Set.indicator (absFirstHitEvent X t k) (fun ω ↦ partialSum X k ω) ω *
        (partialSum X n ω - partialSum X k ω)] = 0 := by
  let prefixTuple : Ω → Fin k → ℝ := fun ω i ↦ X i ω
  let futureTuple : Ω → Fin (n - k) → ℝ := fun ω i ↦ X (k + i) ω
  have hk_pos : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hPrefixTuple : AEMeasurable prefixTuple P := by
    -- The concrete prefix tuple is a.e.-measurable coordinatewise.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    exact (hX_memLp i (Finset.mem_range.mpr (lt_of_lt_of_le i.2 hk_le))).aemeasurable
  have hFutureTuple : AEMeasurable futureTuple P := by
    -- The concrete future tuple is a.e.-measurable coordinatewise after the shift by `k`.
    refine aemeasurable_pi_lambda _ fun i ↦ ?_
    have hki : k + (i : ℕ) < n := by
      omega
    exact (hX_memLp (k + i) (Finset.mem_range.mpr hki)).aemeasurable
  have hPayload :
      AEMeasurable (fun ω ↦ absFirstHitPrefixPayload k t (prefixTuple ω)) P := by
    -- The absolute first-hit payload is measurable on tuple space, hence a.e.-measurable after
    -- composing with the prefix tuple map.
    exact (measurable_absFirstHitPrefixPayload k t).aemeasurable.comp_aemeasurable hPrefixTuple
  have hTail :
      AEMeasurable (fun ω ↦ futureVecSum (n - k) (futureTuple ω)) P := by
    -- The tail block sum is measurable on tuple space and therefore a.e.-measurable.
    exact (measurable_futureVecSum (n - k)).aemeasurable.comp_aemeasurable hFutureTuple
  have hIndep :
      IndepFun (fun ω ↦ absFirstHitPrefixPayload k t (prefixTuple ω))
        (fun ω ↦ futureVecSum (n - k) (futureTuple ω)) P := by
    -- Reuse the same raw tuple independence bridge for the absolute first-hit payload.
    exact prefix_tuple_indep_future_tuple P X n k hk_le hX_indep hX_memLp
      (measurable_absFirstHitPrefixPayload k t).aemeasurable
      (measurable_futureVecSum (n - k)).aemeasurable
  have hTailZero : ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P = 0 := by
    have hnInt :
        Integrable (partialSum X n) P :=
      (partialSum_memLp_two P X (show n ≤ n by rfl) hX_memLp).integrable (by norm_num)
    have hkInt :
        Integrable (partialSum X k) P :=
      (partialSum_memLp_two P X hk_le hX_memLp).integrable (by norm_num)
    -- Rewrite the future block sum as the terminal increment and use that both partial sums are
    -- centered.
    calc
      ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P
        = ∫ ω, (partialSum X n ω - partialSum X k ω) ∂P := by
            refine integral_congr_ae ?_
            exact Filter.Eventually.of_forall (fun ω ↦ futureVecSum_eq_tail_increment X hk_le ω)
      _ = (∫ ω, partialSum X n ω ∂P) - ∫ ω, partialSum X k ω ∂P := by
            rw [integral_sub hnInt hkInt]
      _ = 0 := by
            rw [partialSum_mean_zero P X (show n ≤ n by rfl) hX_mean hX_memLp,
              partialSum_mean_zero P X hk_le hX_mean hX_memLp]
            ring
  have hRewrite :
      (fun ω ↦ absFirstHitPrefixPayload k t (prefixTuple ω) * futureVecSum (n - k) (futureTuple ω))
        =ᵐ[P]
      (fun ω ↦
        Set.indicator (absFirstHitEvent X t k) (fun ω ↦ partialSum X k ω) ω *
          (partialSum X n ω - partialSum X k ω)) := by
    -- The tuple payload and future sum rewrite pointwise to the absolute first-hit layer and tail
    -- increment.
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simp [prefixTuple, futureTuple, abs_first_hit_payload_comp X hk_pos t ω,
      futureVecSum_eq_tail_increment X hk_le ω]
  -- Independence kills the mixed term because the tail increment still has mean zero.
  calc
    ∫ ω,
      Set.indicator (absFirstHitEvent X t k) (fun ω ↦ partialSum X k ω) ω *
        (partialSum X n ω - partialSum X k ω) ∂P
      = ∫ ω, absFirstHitPrefixPayload k t (prefixTuple ω) * futureVecSum (n - k) (futureTuple ω) ∂P := by
          symm
          exact integral_congr_ae hRewrite
    _ =
        (∫ ω, absFirstHitPrefixPayload k t (prefixTuple ω) ∂P) *
          ∫ ω, futureVecSum (n - k) (futureTuple ω) ∂P := by
            exact hIndep.integral_mul_eq_mul_integral hPayload.aestronglyMeasurable
              hTail.aestronglyMeasurable
    _ = 0 := by
          rw [hTailZero, mul_zero]

/-- The one-sided hit indicator is the sum of the disjoint one-sided
first-hit layer indicators. -/
private lemma first_hit_indicator_sum_eq_hit_indicator (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    (fun ω ↦ Finset.sum (Finset.Icc 1 n)
      (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) =
      Set.indicator (oneSidedHitEvent X n t) (fun _ ↦ (1 : ℝ)) := by
  funext ω
  by_cases hω : ω ∈ oneSidedHitEvent X n t
  · rcases exists_firstHitEvent X n t ω hω with ⟨k, hk, hkω⟩
    -- On the hit event, exactly the first hitting layer contributes `1`.
    rw [Finset.sum_eq_single k]
    · simp [hω, hkω]
    · intro l hl hlk
      have hdisj := firstHitEvent_disjoint X hk hl hlk.symm t
      have hl_not : ω ∉ firstHitEvent X t l := by
        intro hlω
        exact (Set.disjoint_left.mp hdisj) hkω hlω
      simp [hl_not]
    · intro hk_not_mem
      exact False.elim (hk_not_mem hk)
  · have hnone : ∀ k ∈ Finset.Icc 1 n, ω ∉ firstHitEvent X t k := by
      intro k hk hkω
      exact hω ⟨k, hk, hkω.2⟩
    -- Off the hit event, all first-hit indicators vanish.
    have hsum :
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      simp [hnone k hk]
    rw [hsum]
    simp [hω]

/-- The absolute hit indicator is the sum of the disjoint absolute
first-hit layer indicators. -/
private lemma abs_first_hit_indicator_sum_eq_hit_indicator (X : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) :
    (fun ω ↦ Finset.sum (Finset.Icc 1 n)
      (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) =
      Set.indicator (absHitEvent X n t) (fun _ ↦ (1 : ℝ)) := by
  funext ω
  by_cases hω : ω ∈ absHitEvent X n t
  · rcases exists_absFirstHitEvent X n t ω hω with ⟨k, hk, hkω⟩
    -- On the absolute hit event, exactly the first absolute hitting layer contributes `1`.
    rw [Finset.sum_eq_single k]
    · simp [hω, hkω]
    · intro l hl hlk
      have hdisj := absFirstHitEvent_disjoint X hk hl hlk.symm t
      have hl_not : ω ∉ absFirstHitEvent X t l := by
        intro hlω
        exact (Set.disjoint_left.mp hdisj) hkω hlω
      simp [hl_not]
    · intro hk_not_mem
      exact False.elim (hk_not_mem hk)
  · have hnone : ∀ k ∈ Finset.Icc 1 n, ω ∉ absFirstHitEvent X t k := by
      intro k hk hkω
      exact hω ⟨k, hk, hkω.2⟩
    -- Off the absolute hit event, all absolute first-hit indicators vanish.
    have hsum :
        Finset.sum (Finset.Icc 1 n)
          (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro k hk
      simp [hnone k hk]
    rw [hsum]
    simp [hω]

/-- The one-sided first-hit layer is null measurable under the `L²`
hypotheses on the first `n` summands. -/
private lemma firstHitEvent_nullMeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) (t : ℝ) :
    NullMeasurableSet (firstHitEvent X t k) P := by
  -- Build the first-hit layer from null measurable threshold events for the shorter partial sums.
  have hprev :
      NullMeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {ω : Ω | partialSum X j ω < t}) P := by
    refine Finset.nullMeasurableSet_biInter (Finset.Icc 1 (k - 1)) fun j hj ↦ ?_
    have hj_le_k : j ≤ k := le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le _ _)
    have hj_le_n : j ≤ n := le_trans hj_le_k hk
    exact
      ((partialSum_memLp_two P X hj_le_n hX_memLp).aestronglyMeasurable).nullMeasurableSet_lt
        aestronglyMeasurable_const
  have hlast : NullMeasurableSet {ω : Ω | t ≤ partialSum X k ω} P := by
    exact
      aestronglyMeasurable_const.nullMeasurableSet_le
        ((partialSum_memLp_two P X hk hX_memLp).aestronglyMeasurable)
  convert hprev.inter hlast using 1
  ext ω
  simp [firstHitEvent]

/-- The absolute first-hit layer is null measurable under the `L²`
hypotheses on the first `n` summands. -/
private lemma absFirstHitEvent_nullMeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) (t : ℝ) :
    NullMeasurableSet (absFirstHitEvent X t k) P := by
  -- The absolute-value layers are built from the same finite intersection pattern.
  have hprev :
      NullMeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {ω : Ω | |partialSum X j ω| < t}) P := by
    refine Finset.nullMeasurableSet_biInter (Finset.Icc 1 (k - 1)) fun j hj ↦ ?_
    have hj_le_k : j ≤ k := le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le _ _)
    have hj_le_n : j ≤ n := le_trans hj_le_k hk
    have hAbs : AEStronglyMeasurable (fun ω ↦ |partialSum X j ω|) P := by
      simpa [Real.norm_eq_abs] using
        ((partialSum_memLp_two P X hj_le_n hX_memLp).aestronglyMeasurable).norm
    exact hAbs.nullMeasurableSet_lt aestronglyMeasurable_const
  have hlast : NullMeasurableSet {ω : Ω | t ≤ |partialSum X k ω|} P := by
    have hAbs : AEStronglyMeasurable (fun ω ↦ |partialSum X k ω|) P := by
      simpa [Real.norm_eq_abs] using
        ((partialSum_memLp_two P X hk hX_memLp).aestronglyMeasurable).norm
    exact aestronglyMeasurable_const.nullMeasurableSet_le hAbs
  convert hprev.inter hlast using 1
  ext ω
  simp [absFirstHitEvent]

/-- The one-sided hit event is null measurable. -/
private lemma oneSidedHitEvent_nullMeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) (t : ℝ) :
    NullMeasurableSet (oneSidedHitEvent X n t) P := by
  -- The hit event is the finite union of the one-sided threshold layers.
  have hunion :
      NullMeasurableSet (⋃ k ∈ Finset.Icc 1 n, {ω : Ω | t ≤ partialSum X k ω}) P := by
    refine Finset.nullMeasurableSet_biUnion (Finset.Icc 1 n) fun k hk ↦ ?_
    exact
      aestronglyMeasurable_const.nullMeasurableSet_le
        ((partialSum_memLp_two P X (Finset.mem_Icc.mp hk).2 hX_memLp).aestronglyMeasurable)
  convert hunion using 1
  ext ω
  simp [oneSidedHitEvent]

/-- The absolute hit event is null measurable. -/
private lemma absHitEvent_nullMeasurable (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ)
    (hX_memLp : ∀ i ∈ Finset.range n, MemLp (X i) 2 P) (t : ℝ) :
    NullMeasurableSet (absHitEvent X n t) P := by
  -- The absolute hit event is the finite union of the absolute-value threshold layers.
  have hunion :
      NullMeasurableSet (⋃ k ∈ Finset.Icc 1 n, {ω : Ω | t ≤ |partialSum X k ω|}) P := by
    refine Finset.nullMeasurableSet_biUnion (Finset.Icc 1 n) fun k hk ↦ ?_
    have hAbs : AEStronglyMeasurable (fun ω ↦ |partialSum X k ω|) P := by
      simpa [Real.norm_eq_abs] using
        ((partialSum_memLp_two P X (Finset.mem_Icc.mp hk).2 hX_memLp).aestronglyMeasurable).norm
    exact aestronglyMeasurable_const.nullMeasurableSet_le hAbs
  convert hunion using 1
  ext ω
  simp [absHitEvent]

/-- The terminal variance of the partial sums is the terminal second
moment because the terminal partial sum is centered. -/
private lemma partialSum_variance_eq_integral_sq (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_mean : ∀ k ∈ Finset.range n, P[X k] = 0)
    (hX_memLp : ∀ k ∈ Finset.range n, MemLp (X k) 2 P) :
    Var[partialSum X n; P] = ∫ ω, (partialSum X n ω)^2 ∂P := by
  have hSn_mean : P[partialSum X n] = 0 :=
    partialSum_mean_zero P X (show n ≤ n by rfl) hX_mean hX_memLp
  have hSn_memLp : MemLp (partialSum X n) 2 P :=
    partialSum_memLp_two P X (show n ≤ n by rfl) hX_memLp
  -- Rewrite the variance through the centered second-moment formula.
  simpa [hSn_mean] using
    (ProbabilityTheory.variance_of_integral_eq_zero hSn_memLp.aemeasurable hSn_mean)

/-- Optimizing the one-sided stopped-square bound at
`c = v / t` gives the textbook ratio `v / (t^2 + v)`. -/
private lemma kolmogorov_shift_ratio {v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    (v + (v / t)^2) / (t + v / t)^2 = v / (t^2 + v) := by
  -- Clear denominators using positivity of `t` and `t^2 + v`.
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hden_ne : t ^ 2 + v ≠ 0 := by
    nlinarith
  field_simp [ht_ne, hden_ne]

/-- The one-sided first-hit decomposition yields the stopped-square bound
`(t + c)^2 * P.real (oneSidedHitEvent X n t) ≤ Var[partialSum X n; P] + c^2`. -/
private lemma oneSidedHit_mul_le_variance_add_sq (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ k ∈ Finset.range n, P[X k] = 0)
    (hX_memLp : ∀ k ∈ Finset.range n, MemLp (X k) 2 P) {t c : ℝ} (ht : 0 < t) (hc : 0 ≤ c) :
    (t + c)^2 * P.real (oneSidedHitEvent X n t) ≤ Var[partialSum X n; P] + c^2 := by
  let hitSet : Set Ω := oneSidedHitEvent X n t
  let hitLayers : Finset ℕ := Finset.Icc 1 n
  let terminalSum : Ω → ℝ := partialSum X n
  let shiftedSquare : Ω → ℝ := fun ω ↦ (terminalSum ω + c)^2
  have hTerminal_memLp : MemLp terminalSum 2 P := by
    simpa [terminalSum] using partialSum_memLp_two P X (show n ≤ n by rfl) hX_memLp
  have hTerminal_int : Integrable terminalSum P := hTerminal_memLp.integrable (by norm_num)
  have hShiftedSquare_int : Integrable shiftedSquare P := by
    simpa [terminalSum, shiftedSquare] using
      (hTerminal_memLp.add (memLp_const c)).integrable_sq
  have hHitSet_null : NullMeasurableSet hitSet P := by
    simpa [hitSet] using oneSidedHitEvent_nullMeasurable P X n hX_memLp t
  have hIndicatorSum :
      (fun ω ↦ Finset.sum hitLayers
        (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) =
        Set.indicator hitSet (fun _ ↦ (1 : ℝ)) := by
    simpa [hitSet, hitLayers] using first_hit_indicator_sum_eq_hit_indicator X n t
  have hWeightedIndicatorSum :
      (fun ω ↦ Finset.sum hitLayers
        (fun k ↦ Set.indicator (firstHitEvent X t k) shiftedSquare ω)) =
        Set.indicator hitSet shiftedSquare := by
    -- Multiply the indicator partition by the common shifted-square weight.
    funext ω
    calc
      Finset.sum hitLayers (fun k ↦ Set.indicator (firstHitEvent X t k) shiftedSquare ω)
        = Finset.sum hitLayers
            (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω * shiftedSquare ω) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simpa [shiftedSquare] using
                (Set.indicator_mul_left (firstHitEvent X t k) (fun _ : Ω ↦ (1 : ℝ))
                  shiftedSquare (i := ω))
      _ =
          (Finset.sum hitLayers
            (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) *
            shiftedSquare ω := by
              rw [Finset.sum_mul]
      _ = Set.indicator hitSet (fun _ ↦ (1 : ℝ)) ω * shiftedSquare ω := by
            rw [congrFun hIndicatorSum ω]
      _ = Set.indicator hitSet shiftedSquare ω := by
            simpa [shiftedSquare] using
              (Set.indicator_mul_left hitSet (fun _ : Ω ↦ (1 : ℝ)) shiftedSquare (i := ω)).symm
  have hLayerMeasureSum :
      ∑ k ∈ hitLayers, P.real (firstHitEvent X t k) = P.real hitSet := by
    -- Integrate the indicator partition with weight `1`.
    calc
      ∑ k ∈ hitLayers, P.real (firstHitEvent X t k)
        = ∑ k ∈ hitLayers,
            ∫ ω, Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω ∂P := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [integral_indicator₀
                (firstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t),
                setIntegral_const]
              simp [smul_eq_mul]
      _ = ∫ ω,
            Finset.sum hitLayers
              (fun k ↦ Set.indicator (firstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω) ∂P := by
            symm
            refine integral_finsetSum _ fun k hk ↦ ?_
            exact (integrable_const 1).indicator₀
              (firstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t)
      _ = ∫ ω, Set.indicator hitSet (fun _ ↦ (1 : ℝ)) ω ∂P := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
            exact congrFun hIndicatorSum ω
      _ = P.real hitSet := by
            rw [integral_indicator₀ hHitSet_null, setIntegral_const]
            simp [smul_eq_mul]
  have hWeightedLayerSum :
      ∑ k ∈ hitLayers, ∫ ω, Set.indicator (firstHitEvent X t k) shiftedSquare ω ∂P
        ≤ ∫ ω, shiftedSquare ω ∂P := by
    have hHitIndicator_int : Integrable (Set.indicator hitSet shiftedSquare) P :=
      hShiftedSquare_int.indicator₀ hHitSet_null
    -- Sum the weighted layer integrals and compare the resulting indicator with the full square.
    calc
      ∑ k ∈ hitLayers, ∫ ω, Set.indicator (firstHitEvent X t k) shiftedSquare ω ∂P
        = ∫ ω, Finset.sum hitLayers
            (fun k ↦ Set.indicator (firstHitEvent X t k) shiftedSquare ω) ∂P := by
              symm
              refine integral_finsetSum _ fun k hk ↦ ?_
              exact hShiftedSquare_int.indicator₀
                (firstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t)
      _ = ∫ ω, Set.indicator hitSet shiftedSquare ω ∂P := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
            exact congrFun hWeightedIndicatorSum ω
      _ ≤ ∫ ω, shiftedSquare ω ∂P := by
            refine integral_mono_ae hHitIndicator_int hShiftedSquare_int ?_
            exact Filter.Eventually.of_forall fun ω ↦ by
              by_cases hω : ω ∈ hitSet
              · simp [hitSet, shiftedSquare, hω]
              · simp [hitSet, shiftedSquare, hω, sq_nonneg]
  have hLayerLower :
      ∀ k ∈ hitLayers,
        (t + c)^2 * P.real (firstHitEvent X t k)
          ≤ ∫ ω, Set.indicator (firstHitEvent X t k) shiftedSquare ω ∂P := by
    intro k hk
    let layerSet : Set Ω := firstHitEvent X t k
    let partialPrefix : Ω → ℝ := partialSum X k
    let tailIncrement : Ω → ℝ := fun ω ↦ partialSum X n ω - partialSum X k ω
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hLayer_null : NullMeasurableSet layerSet P := by
      simpa [layerSet] using firstHitEvent_nullMeasurable P X hk_le hX_memLp t
    have hPrefix_memLp : MemLp partialPrefix 2 P := by
      simpa [partialPrefix] using partialSum_memLp_two P X hk_le hX_memLp
    have hPrefixShift_memLp : MemLp (fun ω ↦ partialPrefix ω + c) 2 P :=
      hPrefix_memLp.add (memLp_const c)
    have hTail_memLp : MemLp tailIncrement 2 P :=
      hTerminal_memLp.sub hPrefix_memLp
    have hPrefixShiftIndicator_memLp :
        MemLp (Set.indicator layerSet (fun ω ↦ partialPrefix ω + c)) 2 P := by
      refine hPrefixShift_memLp.of_le
        (hPrefixShift_memLp.aestronglyMeasurable.indicator₀ hLayer_null) ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [layerSet, partialPrefix] using
          (norm_indicator_le_norm_self (s := layerSet) (f := fun ω ↦ partialPrefix ω + c) ω)
    have hCross_int :
        Integrable
          (fun ω ↦ Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω) P :=
      hPrefixShiftIndicator_memLp.integrable_mul hTail_memLp
    have hPrefixSquare_int :
        Integrable (fun ω ↦ Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω) P := by
      exact hPrefixShift_memLp.integrable_sq.indicator₀ hLayer_null
    have hTailSquare_int :
        Integrable (fun ω ↦ Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) P := by
      exact hTail_memLp.integrable_sq.indicator₀ hLayer_null
    have hExpand :
        ∫ ω, Set.indicator layerSet shiftedSquare ω ∂P
          = ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P
              + 2 *
                ∫ ω,
                  Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω ∂P
              + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
      have hPointwise :
          (fun ω ↦ Set.indicator layerSet shiftedSquare ω) =
            fun ω ↦
              Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω
                + (2 *
                    (Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω *
                      tailIncrement ω)
                  + Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) := by
        funext ω
        by_cases hω : ω ∈ layerSet
        · simp [layerSet, shiftedSquare, partialPrefix, tailIncrement, hω]
          ring
        · simp [layerSet, shiftedSquare, partialPrefix, tailIncrement, hω]
      rw [hPointwise]
      calc
        ∫ ω,
            Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω +
              (2 * (Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω) +
                Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) ∂P
            =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P +
              ∫ ω,
                2 * (Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω) +
                  Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                exact integral_add hPrefixSquare_int ((hCross_int.const_mul 2).add hTailSquare_int)
        _ =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P +
              (∫ ω, 2 * (Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω) ∂P
                + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P) := by
                rw [integral_add (hCross_int.const_mul 2) hTailSquare_int]
        _ =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P +
              2 * ∫ ω, Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω ∂P +
                ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                rw [integral_const_mul]
                ring
    have hCross_zero :
        ∫ ω, Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω * tailIncrement ω ∂P = 0 := by
      simpa [layerSet, partialPrefix, tailIncrement] using
        first_hit_cross_term_zero P X n hX_indep hX_mean hX_memLp hk t c
    have hTailSquare_nonneg :
        0 ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
      exact integral_nonneg fun ω ↦ by
        by_cases hω : ω ∈ layerSet
        · simp [layerSet, tailIncrement, hω, sq_nonneg]
        · simp [layerSet, tailIncrement, hω]
    have hConst_le_prefix :
        ∫ ω, Set.indicator layerSet (fun _ ↦ (t + c)^2) ω ∂P
          ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P := by
      refine integral_mono ((integrable_const ((t + c)^2)).indicator₀ hLayer_null)
        hPrefixSquare_int fun ω ↦ ?_
      by_cases hω : ω ∈ layerSet
      · have hω_layer : ω ∈ layerSet := hω
        change ω ∈ firstHitEvent X t k at hω_layer
        rcases hω_layer with ⟨_, hω_ge⟩
        simp [hω]
        have htc_nonneg : 0 ≤ t + c := by
          linarith
        have hprefix_nonneg : 0 ≤ partialPrefix ω + c := by
          linarith
        nlinarith
      · simp [hω]
    -- First bound the layer by the stopped prefix square, then absorb the nonnegative tail square.
    calc
      (t + c)^2 * P.real (firstHitEvent X t k)
        = ∫ ω, Set.indicator layerSet (fun _ ↦ (t + c)^2) ω ∂P := by
            rw [integral_indicator₀ hLayer_null, setIntegral_const]
            simp [layerSet, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P :=
        hConst_le_prefix
      _ ≤ ∫ ω, Set.indicator layerSet shiftedSquare ω ∂P := by
            calc
              ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P
                ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω + c)^2) ω ∂P
                    + 2 *
                        ∫ ω,
                          Set.indicator layerSet (fun ω ↦ partialPrefix ω + c) ω *
                            tailIncrement ω ∂P
                    + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                      rw [hCross_zero]
                      linarith
              _ = ∫ ω, Set.indicator layerSet shiftedSquare ω ∂P := hExpand.symm
  have hStoppedSquare :
      (t + c)^2 * P.real hitSet ≤ ∫ ω, shiftedSquare ω ∂P := by
    -- Sum the layerwise lower bounds and collapse the layer partition back to the hit event.
    calc
      (t + c)^2 * P.real hitSet
        = (t + c)^2 * ∑ k ∈ hitLayers, P.real (firstHitEvent X t k) := by
            rw [← hLayerMeasureSum]
      _ = ∑ k ∈ hitLayers, (t + c)^2 * P.real (firstHitEvent X t k) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ hitLayers, ∫ ω, Set.indicator (firstHitEvent X t k) shiftedSquare ω ∂P := by
            exact Finset.sum_le_sum fun k hk ↦ hLayerLower k hk
      _ ≤ ∫ ω, shiftedSquare ω ∂P := hWeightedLayerSum
  have hShiftedSecondMoment :
      ∫ ω, shiftedSquare ω ∂P = Var[partialSum X n; P] + c ^ 2 := by
    have hTerminal_mean_zero : P[terminalSum] = 0 := by
      simpa [terminalSum] using partialSum_mean_zero P X (show n ≤ n by rfl) hX_mean hX_memLp
    have hShift_mean : P[fun ω ↦ terminalSum ω + c] = c := by
      -- The centered terminal expectation makes the shift contribute exactly `c`.
      rw [integral_add hTerminal_int (integrable_const c), integral_const, hTerminal_mean_zero]
      simp [smul_eq_mul]
    calc
      ∫ ω, shiftedSquare ω ∂P
        = Var[fun ω ↦ terminalSum ω + c; P] + P[fun ω ↦ terminalSum ω + c] ^ 2 := by
            have hvar :
                Var[fun ω ↦ terminalSum ω + c; P] =
                  ∫ ω, (terminalSum ω + c) ^ 2 ∂P - P[fun ω ↦ terminalSum ω + c] ^ 2 := by
              have hShift_memLp : MemLp (fun ω ↦ terminalSum ω + c) 2 P :=
                hTerminal_memLp.add (memLp_const c)
              exact ProbabilityTheory.variance_eq_sub hShift_memLp
            linarith
      _ = Var[terminalSum; P] + c ^ 2 := by
            rw [ProbabilityTheory.variance_add_const hTerminal_memLp.aestronglyMeasurable c,
              hShift_mean]
      _ = Var[partialSum X n; P] + c ^ 2 := by
            simp [terminalSum]
  -- Put the stopped-square estimate back in the variance form from the theorem statement.
  calc
    (t + c)^2 * P.real (oneSidedHitEvent X n t) ≤ ∫ ω, shiftedSquare ω ∂P := by
      simpa [hitSet] using hStoppedSquare
    _ = Var[partialSum X n; P] + c ^ 2 := hShiftedSecondMoment

/-- The absolute first-hit decomposition yields the stopped-square bound
`t^2 * P.real (absHitEvent X n t) ≤ Var[partialSum X n; P]`. -/
private lemma absHit_mul_le_variance (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ k ∈ Finset.range n, P[X k] = 0)
    (hX_memLp : ∀ k ∈ Finset.range n, MemLp (X k) 2 P) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * P.real (absHitEvent X n t) ≤ Var[partialSum X n; P] := by
  let hitSet : Set Ω := absHitEvent X n t
  let hitLayers : Finset ℕ := Finset.Icc 1 n
  let terminalSum : Ω → ℝ := partialSum X n
  let terminalSquare : Ω → ℝ := fun ω ↦ (terminalSum ω)^2
  have hTerminal_memLp : MemLp terminalSum 2 P := by
    simpa [terminalSum] using partialSum_memLp_two P X (show n ≤ n by rfl) hX_memLp
  have hTerminalSquare_int : Integrable terminalSquare P := by
    simpa [terminalSum, terminalSquare] using hTerminal_memLp.integrable_sq
  have hHitSet_null : NullMeasurableSet hitSet P := by
    simpa [hitSet] using absHitEvent_nullMeasurable P X n hX_memLp t
  have hIndicatorSum :
      (fun ω ↦ Finset.sum hitLayers
        (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) =
        Set.indicator hitSet (fun _ ↦ (1 : ℝ)) := by
    simpa [hitSet, hitLayers] using abs_first_hit_indicator_sum_eq_hit_indicator X n t
  have hWeightedIndicatorSum :
      (fun ω ↦ Finset.sum hitLayers
        (fun k ↦ Set.indicator (absFirstHitEvent X t k) terminalSquare ω)) =
        Set.indicator hitSet terminalSquare := by
    -- Multiply the indicator partition by the common terminal square.
    funext ω
    calc
      Finset.sum hitLayers (fun k ↦ Set.indicator (absFirstHitEvent X t k) terminalSquare ω)
        = Finset.sum hitLayers
            (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω *
              terminalSquare ω) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simpa [terminalSquare] using
                (Set.indicator_mul_left (absFirstHitEvent X t k) (fun _ : Ω ↦ (1 : ℝ))
                  terminalSquare (i := ω))
      _ =
          (Finset.sum hitLayers
            (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω)) *
            terminalSquare ω := by
              rw [Finset.sum_mul]
      _ = Set.indicator hitSet (fun _ ↦ (1 : ℝ)) ω * terminalSquare ω := by
            rw [congrFun hIndicatorSum ω]
      _ = Set.indicator hitSet terminalSquare ω := by
            simpa [terminalSquare] using
              (Set.indicator_mul_left hitSet (fun _ : Ω ↦ (1 : ℝ)) terminalSquare (i := ω)).symm
  have hLayerMeasureSum :
      ∑ k ∈ hitLayers, P.real (absFirstHitEvent X t k) = P.real hitSet := by
    -- Integrate the absolute indicator partition with weight `1`.
    calc
      ∑ k ∈ hitLayers, P.real (absFirstHitEvent X t k)
        = ∑ k ∈ hitLayers,
            ∫ ω, Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω ∂P := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [integral_indicator₀
                (absFirstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t),
                setIntegral_const]
              simp [smul_eq_mul]
      _ = ∫ ω,
            Finset.sum hitLayers
              (fun k ↦ Set.indicator (absFirstHitEvent X t k) (fun _ ↦ (1 : ℝ)) ω) ∂P := by
            symm
            refine integral_finsetSum _ fun k hk ↦ ?_
            exact (integrable_const 1).indicator₀
              (absFirstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t)
      _ = ∫ ω, Set.indicator hitSet (fun _ ↦ (1 : ℝ)) ω ∂P := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
            exact congrFun hIndicatorSum ω
      _ = P.real hitSet := by
            rw [integral_indicator₀ hHitSet_null, setIntegral_const]
            simp [smul_eq_mul]
  have hWeightedLayerSum :
      ∑ k ∈ hitLayers, ∫ ω, Set.indicator (absFirstHitEvent X t k) terminalSquare ω ∂P
        ≤ ∫ ω, terminalSquare ω ∂P := by
    have hHitIndicator_int : Integrable (Set.indicator hitSet terminalSquare) P :=
      hTerminalSquare_int.indicator₀ hHitSet_null
    -- Sum the weighted layer integrals and compare the resulting indicator with the full square.
    calc
      ∑ k ∈ hitLayers, ∫ ω, Set.indicator (absFirstHitEvent X t k) terminalSquare ω ∂P
        = ∫ ω, Finset.sum hitLayers
            (fun k ↦ Set.indicator (absFirstHitEvent X t k) terminalSquare ω) ∂P := by
              symm
              refine integral_finsetSum _ fun k hk ↦ ?_
              exact hTerminalSquare_int.indicator₀
                (absFirstHitEvent_nullMeasurable P X (Finset.mem_Icc.mp hk).2 hX_memLp t)
      _ = ∫ ω, Set.indicator hitSet terminalSquare ω ∂P := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
            exact congrFun hWeightedIndicatorSum ω
      _ ≤ ∫ ω, terminalSquare ω ∂P := by
            refine integral_mono_ae hHitIndicator_int hTerminalSquare_int ?_
            exact Filter.Eventually.of_forall fun ω ↦ by
              by_cases hω : ω ∈ hitSet
              · simp [hitSet, terminalSquare, hω]
              · simp [hitSet, terminalSquare, hω, sq_nonneg]
  have hLayerLower :
      ∀ k ∈ hitLayers,
        t ^ 2 * P.real (absFirstHitEvent X t k)
          ≤ ∫ ω, Set.indicator (absFirstHitEvent X t k) terminalSquare ω ∂P := by
    intro k hk
    let layerSet : Set Ω := absFirstHitEvent X t k
    let partialPrefix : Ω → ℝ := partialSum X k
    let tailIncrement : Ω → ℝ := fun ω ↦ partialSum X n ω - partialSum X k ω
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hLayer_null : NullMeasurableSet layerSet P := by
      simpa [layerSet] using absFirstHitEvent_nullMeasurable P X hk_le hX_memLp t
    have hPrefix_memLp : MemLp partialPrefix 2 P := by
      simpa [partialPrefix] using partialSum_memLp_two P X hk_le hX_memLp
    have hTail_memLp : MemLp tailIncrement 2 P :=
      hTerminal_memLp.sub hPrefix_memLp
    have hPrefixIndicator_memLp : MemLp (Set.indicator layerSet partialPrefix) 2 P := by
      refine hPrefix_memLp.of_le (hPrefix_memLp.aestronglyMeasurable.indicator₀ hLayer_null) ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [layerSet, partialPrefix] using
          (norm_indicator_le_norm_self (s := layerSet) (f := partialPrefix) ω)
    have hCross_int :
        Integrable (fun ω ↦ Set.indicator layerSet partialPrefix ω * tailIncrement ω) P :=
      hPrefixIndicator_memLp.integrable_mul hTail_memLp
    have hPrefixSquare_int :
        Integrable (fun ω ↦ Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω) P := by
      exact hPrefix_memLp.integrable_sq.indicator₀ hLayer_null
    have hTailSquare_int :
        Integrable (fun ω ↦ Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) P := by
      exact hTail_memLp.integrable_sq.indicator₀ hLayer_null
    have hExpand :
        ∫ ω, Set.indicator layerSet terminalSquare ω ∂P
          = ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P
              + 2 * ∫ ω, Set.indicator layerSet partialPrefix ω * tailIncrement ω ∂P
              + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
      have hPointwise :
          (fun ω ↦ Set.indicator layerSet terminalSquare ω) =
            fun ω ↦
              Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω
                + (2 * (Set.indicator layerSet partialPrefix ω * tailIncrement ω)
                  + Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) := by
        funext ω
        by_cases hω : ω ∈ layerSet
        · simp [layerSet, terminalSquare, partialPrefix, tailIncrement, hω]
          ring
        · simp [layerSet, terminalSquare, partialPrefix, tailIncrement, hω]
      rw [hPointwise]
      calc
        ∫ ω,
            Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω +
              (2 * (Set.indicator layerSet partialPrefix ω * tailIncrement ω) +
                Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω) ∂P
            =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P +
              ∫ ω,
                2 * (Set.indicator layerSet partialPrefix ω * tailIncrement ω) +
                  Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                exact integral_add hPrefixSquare_int ((hCross_int.const_mul 2).add hTailSquare_int)
        _ =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P +
              (∫ ω, 2 * (Set.indicator layerSet partialPrefix ω * tailIncrement ω) ∂P
                + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P) := by
                rw [integral_add (hCross_int.const_mul 2) hTailSquare_int]
        _ =
            ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P +
              2 * ∫ ω, Set.indicator layerSet partialPrefix ω * tailIncrement ω ∂P +
                ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                rw [integral_const_mul]
                ring
    have hCross_zero :
        ∫ ω, Set.indicator layerSet partialPrefix ω * tailIncrement ω ∂P = 0 := by
      simpa [layerSet, partialPrefix, tailIncrement] using
        abs_first_hit_cross_term_zero P X n hX_indep hX_mean hX_memLp hk t
    have hTailSquare_nonneg :
        0 ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
      exact integral_nonneg fun ω ↦ by
        by_cases hω : ω ∈ layerSet
        · simp [layerSet, tailIncrement, hω, sq_nonneg]
        · simp [layerSet, tailIncrement, hω]
    have hConst_le_prefix :
        ∫ ω, Set.indicator layerSet (fun _ ↦ t ^ 2) ω ∂P
          ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P := by
      refine integral_mono ((integrable_const (t ^ 2)).indicator₀ hLayer_null) hPrefixSquare_int
        fun ω ↦ ?_
      by_cases hω : ω ∈ layerSet
      · have hω_layer : ω ∈ layerSet := hω
        change ω ∈ absFirstHitEvent X t k at hω_layer
        rcases hω_layer with ⟨_, hω_ge⟩
        simp [hω]
        have hsq : t ^ 2 ≤ |partialPrefix ω| ^ 2 := by
          nlinarith [abs_nonneg (partialPrefix ω), hω_ge]
        simpa [sq_abs] using hsq
      · simp [hω]
    -- The absolute first-hit layer gives the same stopped-square comparison with `c = 0`.
    calc
      t ^ 2 * P.real (absFirstHitEvent X t k)
        = ∫ ω, Set.indicator layerSet (fun _ ↦ t ^ 2) ω ∂P := by
            rw [integral_indicator₀ hLayer_null, setIntegral_const]
            simp [layerSet, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P := hConst_le_prefix
      _ ≤ ∫ ω, Set.indicator layerSet terminalSquare ω ∂P := by
            calc
              ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P
                ≤ ∫ ω, Set.indicator layerSet (fun ω ↦ (partialPrefix ω)^2) ω ∂P
                    + 2 * ∫ ω, Set.indicator layerSet partialPrefix ω * tailIncrement ω ∂P
                    + ∫ ω, Set.indicator layerSet (fun ω ↦ (tailIncrement ω)^2) ω ∂P := by
                      rw [hCross_zero]
                      linarith
              _ = ∫ ω, Set.indicator layerSet terminalSquare ω ∂P := hExpand.symm
  have hStoppedSquare :
      t ^ 2 * P.real hitSet ≤ ∫ ω, terminalSquare ω ∂P := by
    -- Sum the layerwise lower bounds and collapse the layer partition back to the hit event.
    calc
      t ^ 2 * P.real hitSet = t ^ 2 * ∑ k ∈ hitLayers, P.real (absFirstHitEvent X t k) := by
        rw [← hLayerMeasureSum]
      _ = ∑ k ∈ hitLayers, t ^ 2 * P.real (absFirstHitEvent X t k) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ hitLayers, ∫ ω, Set.indicator (absFirstHitEvent X t k) terminalSquare ω ∂P := by
        exact Finset.sum_le_sum fun k hk ↦ hLayerLower k hk
      _ ≤ ∫ ω, terminalSquare ω ∂P := hWeightedLayerSum
  -- Identify the terminal square integral with the variance of the centered terminal sum.
  calc
    t ^ 2 * P.real (absHitEvent X n t) ≤ ∫ ω, terminalSquare ω ∂P := by
      simpa [hitSet] using hStoppedSquare
    _ = Var[partialSum X n; P] := by
      symm
      exact partialSum_variance_eq_integral_sq P X n hX_mean hX_memLp

-- Proof sketch: decompose the event according to the first index `k` for which `partialSum X k`
-- exceeds `t`, use independence of the past and future increments, and optimize the resulting
-- bound with the choice `c = Var[partialSum X n; P] / t`.
/-- Kolmogorov's one-sided maximal inequality. For the first `n` independent, centered,
square-integrable real variables, the probability that a partial sum reaches `t > 0`
is at most `v / (t² + v)`, where `v` is the variance of the terminal partial sum. -/
theorem measure_oneSidedHitEvent_le_kolmogorov (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ k ∈ Finset.range n, P[X k] = 0)
    (hX_memLp : ∀ k ∈ Finset.range n, MemLp (X k) 2 P) {t : ℝ} (ht : 0 < t) :
    P (oneSidedHitEvent X n t) ≤
      ENNReal.ofReal (Var[partialSum X n; P] / (t ^ 2 + Var[partialSum X n; P])) :=
  by
  let c : ℝ := Var[partialSum X n; P] / t
  have hc : 0 ≤ c := by
    -- The optimizing shift is nonnegative because the variance is nonnegative and `t > 0`.
    exact div_nonneg (ProbabilityTheory.variance_nonneg (partialSum X n) P) ht.le
  have hStopped :=
    oneSidedHit_mul_le_variance_add_sq P X n hX_indep hX_mean hX_memLp ht hc
  have hden_pos : 0 < (t + c) ^ 2 := by
    have htc_pos : 0 < t + c := by
      linarith
    positivity
  have hReal :
      P.real (oneSidedHitEvent X n t) ≤
        Var[partialSum X n; P] / (t ^ 2 + Var[partialSum X n; P]) := by
    have hRatio :
        P.real (oneSidedHitEvent X n t) ≤
          (Var[partialSum X n; P] + c ^ 2) / (t + c) ^ 2 := by
      exact (le_div_iff₀ hden_pos).2 (by simpa [mul_comm] using hStopped)
    -- Substitute the optimizing choice `c = Var[partialSum X n; P] / t`.
    calc
      P.real (oneSidedHitEvent X n t) ≤
          (Var[partialSum X n; P] + c ^ 2) / (t + c) ^ 2 := hRatio
      _ = Var[partialSum X n; P] / (t ^ 2 + Var[partialSum X n; P]) := by
            simpa [c] using
              (kolmogorov_shift_ratio
                (ProbabilityTheory.variance_nonneg (partialSum X n) P) ht)
  -- Convert the real-valued probability estimate back to the `ENNReal` statement.
  rw [← MeasureTheory.ofReal_measureReal (μ := P) (s := oneSidedHitEvent X n t)]
  exact ENNReal.ofReal_le_ofReal hReal

-- Proof sketch: repeat the first-exit decomposition for the event that `|partialSum X k|` reaches
-- `t`, now with the stopped sets defined by the first index where the absolute value crosses the
-- threshold, and take `c = 0` in the same second-moment estimate.
/-- Kolmogorov's absolute maximal inequality. For the first `n` independent, centered,
square-integrable real variables, the probability that the absolute value of a partial
sum reaches `t > 0` is at most `v / t²`, where `v` is the variance of the terminal partial sum. -/
theorem measure_absHitEvent_le_kolmogorov (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    (hX_mean : ∀ k ∈ Finset.range n, P[X k] = 0)
    (hX_memLp : ∀ k ∈ Finset.range n, MemLp (X k) 2 P) {t : ℝ} (ht : 0 < t) :
    P (absHitEvent X n t) ≤
      ENNReal.ofReal (Var[partialSum X n; P] / t ^ 2) :=
  by
  have hStopped := absHit_mul_le_variance P X n hX_indep hX_mean hX_memLp ht
  have hden_pos : 0 < t ^ 2 := by
    positivity
  have hReal : P.real (absHitEvent X n t) ≤ Var[partialSum X n; P] / t ^ 2 := by
    -- Divide the stopped-square estimate by the positive threshold square.
    exact (le_div_iff₀ hden_pos).2 (by simpa [mul_comm] using hStopped)
  -- Convert the real-valued probability estimate back to the `ENNReal` statement.
  rw [← MeasureTheory.ofReal_measureReal (μ := P) (s := absHitEvent X n t)]
  exact ENNReal.ofReal_le_ofReal hReal

/-- The excursion event where some partial sum at an index in `Finset.Icc 1 (j - 1)`
has absolute value at least `t` and the absolute pivot sum at `j` is below `a`. -/
@[expose] def prePivotExcursionEvent (X : ℕ → Ω → ℝ) (j : ℕ) (t a : ℝ) : Set Ω :=
  {ω | (∃ k ∈ Finset.Icc 1 (j - 1), t ≤ |partialSum X k ω|) ∧ |partialSum X j ω| < a}

/-- The excursion event where the absolute pivot sum at `j` is below `a` and some partial
sum at an index in `Finset.Icc (j + 1) n` has absolute value at least `t`. -/
@[expose] def postPivotExcursionEvent (X : ℕ → Ω → ℝ) (j n : ℕ) (t a : ℝ) : Set Ω :=
  {ω | |partialSum X j ω| < a ∧ ∃ k ∈ Finset.Icc (j + 1) n, t ≤ |partialSum X k ω|}

/-- For `n > 0`, some pivot index in `Finset.Icc 1 n` attains the finite supremum
of the absolute partial-sum tail probabilities at threshold `t`. -/
lemma existsPivotAbsTail_eq_sup (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (n : ℕ)
    (hn : 0 < n) (t : ℝ) :
    ∃ j ∈ Finset.Icc 1 n,
      (Finset.Icc 1 n).sup (fun k ↦ P {ω | t ≤ |partialSum X k ω|}) =
        P {ω | t ≤ |partialSum X j ω|} := by
  have hnonempty : (Finset.Icc 1 n).Nonempty := by
    refine ⟨1, Finset.mem_Icc.mpr ?_⟩
    exact ⟨le_rfl, Nat.succ_le_of_lt hn⟩
  -- A finite supremum is attained on a nonempty finite set.
  simpa using
    Finset.exists_mem_eq_sup (Finset.Icc 1 n) hnonempty
      (fun k ↦ P {ω | t ≤ |partialSum X k ω|})

/-- An absolute partial-sum tail probability at threshold `t` is bounded by the tail
probability at a pivot attaining the finite supremum over `Finset.Icc 1 n`. -/
lemma tailProb_le_pivotTail_of_eq_sup (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n j : ℕ) {t : ℝ} (hj_sup :
      (Finset.Icc 1 n).sup (fun k ↦ P {ω | t ≤ |partialSum X k ω|}) =
        P {ω | t ≤ |partialSum X j ω|}) :
    ∀ k ∈ Finset.Icc 1 n, P {ω | t ≤ |partialSum X k ω|} ≤ P {ω | t ≤ |partialSum X j ω|} := by
  -- Rewrite through the chosen supremum value and compare with `Finset.le_sup`.
  intro k hk
  rw [← hj_sup]
  let tailProb : ℕ → ENNReal := fun l ↦ P {ω | t ≤ |partialSum X l ω|}
  change tailProb k ≤ (Finset.Icc 1 n).sup tailProb
  exact Finset.le_sup hk

/-- On an absolute first-hit layer at threshold `t`, a terminal sum of absolute value
less than `t / 3` forces the terminal increment to have absolute value at least `2 * (t / 3)`. -/
lemma absFirstHitEvent_inter_terminalSmall_subset
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) {t : ℝ} :
    absFirstHitEvent X t k ∩ {ω | |partialSum X n ω| < t / 3} ⊆
      absFirstHitEvent X t k ∩
        {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
  intro ω hω
  rcases hω with ⟨hfirst, hterminal_small⟩
  refine ⟨hfirst, ?_⟩
  rcases hfirst with ⟨_, hk_hit⟩
  by_contra htail
  have hterminal_small' : |partialSum X n ω| < t / 3 := hterminal_small
  have htail_small : |partialSum X k ω - partialSum X n ω| < 2 * (t / 3) := by
    simpa [abs_sub_comm] using lt_of_not_ge htail
  -- if both the terminal sum and the tail increment were small, then the hit sum
  -- `S_k = (S_k - S_n) + S_n` would also stay below `t`, contradicting the layer condition.
  have htriangle :
      |partialSum X k ω| ≤
        |partialSum X k ω - partialSum X n ω| + |partialSum X n ω| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      (abs_add_le (partialSum X k ω - partialSum X n ω) (partialSum X n ω))
  have hsum_small :
      |partialSum X k ω - partialSum X n ω| + |partialSum X n ω| < t := by
    nlinarith
  exact not_lt_of_ge hk_hit (lt_of_le_of_lt htriangle hsum_small)

/-- Every prefix partial sum up to `n` is measurable once the first
`n` coordinates are measurable. -/
private lemma measurable_partialSum (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hX_meas : ∀ i : Fin n, Measurable (X i)) (hk : k ≤ n) :
    Measurable (partialSum X k) := by
  -- expand the finite sum and use measurability of each prefix coordinate.
  unfold partialSum
  refine Finset.measurable_sum (Finset.range k) ?_
  intro i hi
  exact hX_meas ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩

/-- A first absolute hitting layer is measurable if the coordinates up to the horizon
are measurable and the layer index is within that horizon. -/
lemma measurableSet_absFirstHitEvent (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hX_meas : ∀ i : Fin n, Measurable (X i)) (hk : k ≤ n) (t : ℝ) :
    MeasurableSet (absFirstHitEvent X t k) := by
  -- the layer is a finite intersection of measurable absolute-value thresholds.
  have hEq :
      absFirstHitEvent X t k =
        (⋂ j ∈ Finset.Icc 1 (k - 1), {ω : Ω | |partialSum X j ω| < t}) ∩
          {ω | t ≤ |partialSum X k ω|} := by
    ext ω
    simp [absFirstHitEvent]
  have hprev :
      MeasurableSet (⋂ j ∈ Finset.Icc 1 (k - 1), {ω : Ω | |partialSum X j ω| < t}) := by
    refine Finset.measurableSet_biInter (Finset.Icc 1 (k - 1)) fun j hj ↦ ?_
    have hj_le_k : j ≤ k := le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le _ _)
    have hj_le_n : j ≤ n := le_trans hj_le_k hk
    have hAbs : Measurable (fun ω ↦ |partialSum X j ω|) := by
      simpa only [Real.norm_eq_abs] using (measurable_partialSum X hX_meas hj_le_n).norm
    exact measurableSet_lt hAbs measurable_const
  have hlast : MeasurableSet {ω : Ω | t ≤ |partialSum X k ω|} := by
    have hAbs : Measurable (fun ω ↦ |partialSum X k ω|) := by
      simpa only [Real.norm_eq_abs] using (measurable_partialSum X hX_meas hk).norm
    exact measurableSet_le measurable_const hAbs
  rw [hEq]
  exact hprev.inter hlast

/-- The tuple-space large future-increment event at level
`2 * (t / 3)`. -/
private def futureLargeIncrementSet (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {z | 2 * (t / 3) ≤ |futureVecSum m z|}

/-- The tuple-space large future-increment event is measurable. -/
private lemma measurableSet_futureLargeIncrementSet (m : ℕ) (t : ℝ) :
    MeasurableSet (futureLargeIncrementSet m t) := by
  -- this is the measurable threshold preimage of the future tuple sum.
  unfold futureLargeIncrementSet
  have hAbs : Measurable (fun z ↦ |futureVecSum m z|) := by
    simpa only [Real.norm_eq_abs] using (measurable_futureVecSum m).norm
  exact measurableSet_le measurable_const hAbs

/-- Evaluating the prefix tuple identifies the local first-hit event
with the corresponding tuple-space preimage. -/
private lemma preimage_absFirstHitPrefixSet_eq_absFirstHitEvent
    (X : ℕ → Ω → ℝ) (k : ℕ) (t : ℝ) :
    (fun ω ↦ fun i : Fin k ↦ X i ω) ⁻¹' absFirstHitPrefixSet k t = absFirstHitEvent X t k := by
  -- rewrite the tuple prefix sums back to the original partial sums coordinatewise.
  ext ω
  constructor
  · intro hω
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hzj := Set.mem_iInter.1 (Set.mem_iInter.1 hω.1 j) hj
      simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hzj
    · simpa [absFirstHitPrefixSet, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hω.2
  · intro hω
    rcases hω with ⟨hprev, hkge⟩
    refine ⟨?_, ?_⟩
    · refine Set.mem_iInter.2 fun j ↦ Set.mem_iInter.2 fun hj ↦ ?_
      have hj' := Finset.mem_Icc.mp hj
      simpa [prefixVec_eq_partialSum X (le_trans hj'.2 (Nat.sub_le _ _)) ω] using hprev j hj
    · simpa [absFirstHitPrefixSet, prefixVec_eq_partialSum X (show k ≤ k by rfl) ω] using hkge

/-- The future tuple identifies the tail-increment event with the
corresponding tuple-space preimage. -/
private lemma preimage_futureLargeIncrementSet_eq_tailIncrementEvent
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    (fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω) ⁻¹' futureLargeIncrementSet (n - k) t =
      {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
  -- the future tuple sum is exactly the terminal tail increment `S_n - S_k`.
  ext ω
  simp [futureLargeIncrementSet, futureVecSum_eq_tail_increment X hk ω]

/-- The filtered past indices `{i < k}` inside `Fin n`. -/
private def pastIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k

/-- The filtered future indices `{i ≥ k}` inside `Fin n`. -/
private def futureIdx (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ k ≤ (i : ℕ)

/-- View `i : Fin k` as the corresponding element of `Fin n`. -/
private def pastIndex {n k : ℕ} (hk : k ≤ n) (i : Fin k) : Fin n :=
  ⟨i, lt_of_lt_of_le i.2 hk⟩

/-- The embedded prefix index belongs to the filtered past block. -/
private lemma pastIndex_mem_pastIdx {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    pastIndex hk i ∈ pastIdx n k := by
  -- every `Fin k` index is strictly smaller than `k` by construction.
  simp [pastIdx, pastIndex, i.2]

/-- `Fin k` reindexed as the subtype of the filtered past block. -/
private def pastIndexEmbedding {n k : ℕ} (hk : k ≤ n) (i : Fin k) : pastIdx n k :=
  ⟨pastIndex hk i, pastIndex_mem_pastIdx hk i⟩

/-- The shifted future index `k + i` still lies in `Fin n`. -/
private lemma futureIndex_lt {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    k + (i : ℕ) < n := by
  -- `i < n - k` is exactly the remaining room after the shift by `k`.
  omega

/-- View `i : Fin (n - k)` as the corresponding future index in
`Fin n`. -/
private def futureIndex {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) : Fin n :=
  ⟨k + i, futureIndex_lt hk i⟩

/-- The shifted future index belongs to the filtered future block. -/
private lemma futureIndex_mem_futureIdx {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) :
    futureIndex hk i ∈ futureIdx n k := by
  -- the shifted index is in the future block because it is at least `k`.
  simp [futureIdx, futureIndex]

/-- `Fin (n - k)` reindexed as the subtype of the filtered future
block. -/
private def futureIndexEmbedding {n k : ℕ} (hk : k ≤ n) (i : Fin (n - k)) : futureIdx n k :=
  ⟨futureIndex hk i, futureIndex_mem_futureIdx hk i⟩

/-- Reindex a filtered past tuple to the raw prefix tuple. -/
private def pastToPrefix {n k : ℕ} (hk : k ≤ n) : (pastIdx n k → ℝ) → Fin k → ℝ :=
  fun z i ↦ z (pastIndexEmbedding hk i)

/-- Reindex a filtered future tuple to the raw suffix tuple. -/
private def futureToSuffix {n k : ℕ} (hk : k ≤ n) :
    (futureIdx n k → ℝ) → Fin (n - k) → ℝ :=
  fun z i ↦ z (futureIndexEmbedding hk i)

/-- The past reindexing map is measurable. -/
private lemma measurable_pastToPrefix {n k : ℕ} (hk : k ≤ n) :
    Measurable (pastToPrefix hk) := by
  -- every output coordinate is just evaluation at the matching filtered past
  -- index.
  refine measurable_pi_lambda _ fun i ↦ ?_
  simpa [pastToPrefix] using
    (measurable_pi_apply (pastIndexEmbedding hk i) :
      Measurable fun z : pastIdx n k → ℝ ↦ z (pastIndexEmbedding hk i))

/-- The future reindexing map is measurable. -/
private lemma measurable_futureToSuffix {n k : ℕ} (hk : k ≤ n) :
    Measurable (futureToSuffix hk) := by
  -- every output coordinate is evaluation at the corresponding shifted future
  -- index.
  refine measurable_pi_lambda _ fun i ↦ ?_
  simpa [futureToSuffix] using
    (measurable_pi_apply (futureIndexEmbedding hk i) :
      Measurable fun z : futureIdx n k → ℝ ↦ z (futureIndexEmbedding hk i))

/-- Reindexing the filtered past tuple recovers the raw prefix tuple. -/
private lemma pastToPrefix_comp_pastCoord (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    pastToPrefix hk (fun i : pastIdx n k ↦ X i ω) = fun i : Fin k ↦ X i ω := by
  -- the filtered past embedding has the same underlying natural index as `i`.
  funext i
  rfl

/-- Reindexing the filtered future tuple recovers the raw suffix
tuple. -/
private lemma futureToSuffix_comp_futureCoord (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    futureToSuffix hk (fun i : futureIdx n k ↦ X i ω) =
      fun i : Fin (n - k) ↦ X (k + i) ω := by
  -- the future embedding records exactly the shifted index `k + i`.
  funext i
  rfl

/-- The filtered past and future coordinate blocks are independent. -/
private lemma filteredPastFutureIndep (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n k : ℕ) (hk : k ≤ n) (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P) :
    IndepFun (fun ω ↦ fun i : pastIdx n k ↦ X i ω)
      (fun ω ↦ fun i : futureIdx n k ↦ X i ω) P := by
  have hdisj : Disjoint (pastIdx n k) (futureIdx n k) := by
    -- no index can be simultaneously `< k` and `≥ k`.
    refine Finset.disjoint_left.mpr ?_
    intro i hiPast hiFuture
    simp only [pastIdx, futureIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hiPast hiFuture
    exact hiPast.not_ge hiFuture
  -- Disjoint finite coordinate blocks inherit independence from the full family.
  simpa using hX_indep.indepFun_finset (pastIdx n k) (futureIdx n k) hdisj hX_meas

/-- On each first-hit layer, the layer event is independent of the
future tail-increment event. -/
private lemma measure_absFirstHitEvent_inter_tailIncrement
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (n : ℕ)
    (hX_meas : ∀ i : Fin n, Measurable (X i)) (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P)
    {t : ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 n) :
    P (absFirstHitEvent X t k ∩ {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|}) =
      P (absFirstHitEvent X t k) *
        P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
  let pastCoord : Ω → pastIdx n k → ℝ := fun ω i ↦ X i ω
  let futureCoord : Ω → futureIdx n k → ℝ := fun ω i ↦ X i ω
  let prefixSet : Set (pastIdx n k → ℝ) := pastToPrefix (Finset.mem_Icc.mp hk).2 ⁻¹'
    absFirstHitPrefixSet k t
  let futureSet : Set (futureIdx n k → ℝ) := futureToSuffix (Finset.mem_Icc.mp hk).2 ⁻¹'
    futureLargeIncrementSet (n - k) t
  have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hIndep : IndepFun pastCoord futureCoord P :=
    filteredPastFutureIndep P X n k hk_le hX_meas hX_indep
  have hPrefixSet : MeasurableSet prefixSet := by
    -- pull back the measurable tuple-space first-hit set along the past reindexing.
    exact (measurableSet_absFirstHitPrefixSet k t).preimage (measurable_pastToPrefix hk_le)
  have hFutureSet : MeasurableSet futureSet := by
    -- pull back the measurable tuple-space future-increment set along the future
    -- reindexing.
    exact (measurableSet_futureLargeIncrementSet (n - k) t).preimage
      (measurable_futureToSuffix hk_le)
  have hPastEq :
      pastToPrefix hk_le ∘ pastCoord = fun ω ↦ fun i : Fin k ↦ X i ω := by
    -- the filtered past coordinates already enumerate the raw prefix tuple.
    funext ω
    exact pastToPrefix_comp_pastCoord X hk_le ω
  have hFutureEq :
      futureToSuffix hk_le ∘ futureCoord =
        fun ω ↦ fun i : Fin (n - k) ↦ X (k + i) ω := by
    -- the filtered future coordinates already enumerate the shifted suffix tuple.
    funext ω
    exact futureToSuffix_comp_futureCoord X hk_le ω
  have hPastPreimage :
      pastCoord ⁻¹' prefixSet = absFirstHitEvent X t k := by
    -- rewrite the past preimage through the concrete prefix tuple map.
    change (pastToPrefix hk_le ∘ pastCoord) ⁻¹' absFirstHitPrefixSet k t =
      absFirstHitEvent X t k
    rw [hPastEq]
    exact preimage_absFirstHitPrefixSet_eq_absFirstHitEvent X k t
  have hFuturePreimage :
      futureCoord ⁻¹' futureSet =
        {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
    -- rewrite the future preimage through the concrete shifted suffix tuple map.
    change (futureToSuffix hk_le ∘ futureCoord) ⁻¹' futureLargeIncrementSet (n - k) t =
      {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|}
    rw [hFutureEq]
    exact preimage_futureLargeIncrementSet_eq_tailIncrementEvent X hk_le t
  -- once both events are identified as measurable preimages, independence gives the
  -- product formula directly.
  calc
    P (absFirstHitEvent X t k ∩ {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|}) =
        P (pastCoord ⁻¹' prefixSet ∩ futureCoord ⁻¹' futureSet) := by
          rw [hPastPreimage, hFuturePreimage]
    _ = P (pastCoord ⁻¹' prefixSet) * P (futureCoord ⁻¹' futureSet) := by
          exact hIndep.measure_inter_preimage_eq_mul prefixSet futureSet hPrefixSet hFutureSet
    _ = P (absFirstHitEvent X t k) *
          P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
          rw [hPastPreimage, hFuturePreimage]

/-- Intersecting `absHitEvent X n t` with a measurable set splits into
the finite sum over its disjoint local first-hit layers. -/
private lemma measure_absHitEvent_inter_eq_sum_layers (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_meas : ∀ i : Fin n, Measurable (X i)) {t : ℝ} {B : Set Ω}
    (hB : MeasurableSet B) :
    P (absHitEvent X n t ∩ B) = ∑ k ∈ Finset.Icc 1 n, P (absFirstHitEvent X t k ∩ B) := by
  have hUnion :
      absHitEvent X n t ∩ B = ⋃ k ∈ Finset.Icc 1 n, absFirstHitEvent X t k ∩ B := by
    -- each hit belongs to its least first-hit layer, and every layer point is a
    -- hit by definition.
    ext ω
    constructor
    · intro hω
      rcases hω with ⟨hhit, hBω⟩
      rcases exists_absFirstHitEvent X n t ω hhit with ⟨k, hk, hkω⟩
      exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, ⟨hkω, hBω⟩⟩⟩
    · intro hω
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω
      rcases hω with ⟨k, hk, hkω, hBω⟩
      exact ⟨⟨k, hk, hkω.2⟩, hBω⟩
  have hDisjoint :
      Set.PairwiseDisjoint (↑(Finset.Icc 1 n)) fun k ↦ absFirstHitEvent X t k ∩ B := by
    -- distinct first-hit layers are already disjoint, and intersecting with the
    -- same measurable set preserves disjointness.
    intro k hk l hl hkl
    refine Set.disjoint_left.2 ?_
    intro ω hωk hωl
    exact Set.disjoint_left.mp (absFirstHitEvent_disjoint X hk hl hkl t) hωk.1 hωl.1
  have hMeas :
      ∀ k ∈ Finset.Icc 1 n, MeasurableSet (absFirstHitEvent X t k ∩ B) := by
    -- each layer is measurable, hence so is its intersection with `B`.
    intro k hk
    exact (measurableSet_absFirstHitEvent X hX_meas (Finset.mem_Icc.mp hk).2 t).inter hB
  -- after normalizing to a finite disjoint union, the measure is the sum of the
  -- layer measures.
  rw [hUnion, measure_biUnion_finset hDisjoint hMeas]

/-- The terminal increment tail at level `2 * (t / 3)` is controlled by
the two `t / 3` tails of the prefix and terminal partial sums. -/
lemma measure_tailIncrement_le_add_partialSum_tails (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) {n k : ℕ} (hk : k ≤ n) {t : ℝ} :
    P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} ≤
      P {ω | t / 3 ≤ |partialSum X k ω|} + P {ω | t / 3 ≤ |partialSum X n ω|} := by
  have hsubset :
      {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} ⊆
        {ω | t / 3 ≤ |partialSum X k ω|} ∪ {ω | t / 3 ≤ |partialSum X n ω|} := by
    intro ω hω
    by_cases hk_small : |partialSum X k ω| < t / 3
    · right
      by_contra hn_small
      have hterminal_small : |partialSum X n ω| < t / 3 := lt_of_not_ge hn_small
      -- if both endpoint partial sums were below `t / 3`, then the increment
      -- between them would stay below `2 * (t / 3)` by the triangle inequality.
      have htriangle :
          |partialSum X n ω - partialSum X k ω| ≤
            |partialSum X n ω| + |partialSum X k ω| := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          (abs_add_le (partialSum X n ω) (-partialSum X k ω))
      have htail_small : |partialSum X n ω - partialSum X k ω| < 2 * (t / 3) := by
        nlinarith
      exact not_lt_of_ge hω htail_small
    · left
      exact not_lt.mp hk_small
  calc
    P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} ≤
        P ({ω | t / 3 ≤ |partialSum X k ω|} ∪ {ω | t / 3 ≤ |partialSum X n ω|}) := P.mono hsubset
    _ ≤ P {ω | t / 3 ≤ |partialSum X k ω|} + P {ω | t / 3 ≤ |partialSum X n ω|} :=
      measure_union_le _ _

/-- For a positive horizon and independent measurable coordinates, the probability of an
absolute hit at level `t` with terminal absolute sum below `t / 3` is at most twice the largest
partial-sum tail probability at level `t / 3` times the probability of a hit. -/
lemma measure_absHitEvent_inter_terminalSmall_le (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P) (hn : 0 < n) {t : ℝ} :
    P (absHitEvent X n t ∩ {ω | |partialSum X n ω| < t / 3}) ≤
      (2 * (Finset.Icc 1 n).sup (fun k ↦ P {ω | t / 3 ≤ |partialSum X k ω|})) *
        P (absHitEvent X n t) := by
  let terminalSmall : Set Ω := {ω | |partialSum X n ω| < t / 3}
  let tailSup : ENNReal := (Finset.Icc 1 n).sup fun k ↦ P {ω | t / 3 ≤ |partialSum X k ω|}
  have hTerminalSmall :
      MeasurableSet terminalSmall := by
    -- the terminal-small event is a measurable absolute-value threshold.
    have hAbs : Measurable (fun ω ↦ |partialSum X n ω|) := by
      simpa only [Real.norm_eq_abs] using (measurable_partialSum X hX_meas le_rfl).norm
    exact measurableSet_lt hAbs measurable_const
  have hHitDecomp :
      P (absHitEvent X n t) = ∑ k ∈ Finset.Icc 1 n, P (absFirstHitEvent X t k) := by
    -- apply the layer partition with `B = Set.univ`.
    simpa using
      (measure_absHitEvent_inter_eq_sum_layers P X n hX_meas (t := t) (B := Set.univ)
        MeasurableSet.univ)
  have hLayerBound :
      ∀ k ∈ Finset.Icc 1 n,
        P (absFirstHitEvent X t k ∩ terminalSmall) ≤
          (2 * tailSup) * P (absFirstHitEvent X t k) := by
    intro k hk
    have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hkTail :
        P {ω | t / 3 ≤ |partialSum X k ω|} ≤ tailSup := by
      -- every layer index contributes at most the common finite supremum.
      let tailProb : ℕ → ENNReal := fun j ↦ P {ω | t / 3 ≤ |partialSum X j ω|}
      change tailProb k ≤ (Finset.Icc 1 n).sup tailProb
      exact Finset.le_sup hk
    have hnTail :
        P {ω | t / 3 ≤ |partialSum X n ω|} ≤ tailSup := by
      -- the terminal index `n` also lies in `Finset.Icc 1 n` because `n > 0`.
      let tailProb : ℕ → ENNReal := fun j ↦ P {ω | t / 3 ≤ |partialSum X j ω|}
      change tailProb n ≤ (Finset.Icc 1 n).sup tailProb
      exact Finset.le_sup (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hn, le_rfl⟩)
    have hTailBound :
        P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} ≤ 2 * tailSup := by
      -- control the tail increment by the two endpoint tails and then compare both
      -- endpoint tails with the same supremum.
      calc
        P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} ≤
            P {ω | t / 3 ≤ |partialSum X k ω|} + P {ω | t / 3 ≤ |partialSum X n ω|} := by
              exact measure_tailIncrement_le_add_partialSum_tails P X hk_le
        _ ≤ tailSup + tailSup := add_le_add hkTail hnTail
        _ = 2 * tailSup := by
              simp [two_mul]
    -- enlarge the layer by the tail-increment event, factor by independence, and
    -- use the uniform `2 * tailSup` bound on the tail factor.
    calc
      P (absFirstHitEvent X t k ∩ terminalSmall) ≤
          P (absFirstHitEvent X t k ∩
            {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|}) := by
            exact P.mono (absFirstHitEvent_inter_terminalSmall_subset X hk_le)
      _ = P (absFirstHitEvent X t k) *
            P {ω | 2 * (t / 3) ≤ |partialSum X n ω - partialSum X k ω|} := by
            exact measure_absFirstHitEvent_inter_tailIncrement P X n hX_meas hX_indep hk
      _ ≤ P (absFirstHitEvent X t k) * (2 * tailSup) := by
            gcongr
      _ = (2 * tailSup) * P (absFirstHitEvent X t k) := by
            rw [mul_comm]
  have hSumBound :
      ∑ k ∈ Finset.Icc 1 n, P (absFirstHitEvent X t k ∩ terminalSmall) ≤
        ∑ k ∈ Finset.Icc 1 n, (2 * tailSup) * P (absFirstHitEvent X t k) := by
    -- sum the uniform layerwise bounds over the finite partition.
    exact Finset.sum_le_sum fun k hk ↦ hLayerBound k hk
  -- substitute the partition of the hit event and factor out the common
  -- coefficient `2 * tailSup`.
  calc
    P (absHitEvent X n t ∩ terminalSmall) =
        ∑ k ∈ Finset.Icc 1 n, P (absFirstHitEvent X t k ∩ terminalSmall) := by
          simpa [terminalSmall] using
            (measure_absHitEvent_inter_eq_sum_layers P X n hX_meas (t := t) hTerminalSmall)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (2 * tailSup) * P (absFirstHitEvent X t k) := hSumBound
    _ = (2 * tailSup) * ∑ k ∈ Finset.Icc 1 n, P (absFirstHitEvent X t k) := by
          rw [← Finset.mul_sum]
    _ = (2 * tailSup) * P (absHitEvent X n t) := by
          rw [← hHitDecomp]
    _ = (2 * (Finset.Icc 1 n).sup (fun k ↦ P {ω | t / 3 ≤ |partialSum X k ω|})) *
          P (absHitEvent X n t) := by
          rfl

-- Decompose by the first absolute crossing of `t`. Independence factors each first-hit
-- layer from the terminal increment `S_n - S_k`, whose tail is bounded by the two endpoint tails.
/-- Etemadi's maximal inequality for a finite family of independent measurable real random
variables. At a positive threshold `t`, the probability that an absolute partial sum reaches
`t` is at most three times the largest partial-sum tail probability at level `t / 3`. -/
theorem measure_absHitEvent_le_etemadi (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (n : ℕ) (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_indep : iIndepFun (fun i : Fin n ↦ X i) P) {t : ℝ} (ht : 0 < t) :
    P (absHitEvent X n t) ≤
      3 *
        (Finset.Icc 1 n).sup fun k ↦
          P {ω | t / 3 ≤ |partialSum X k ω|} := by
  by_cases h0 : n = 0
  · -- The empty interval `Finset.Icc 1 0` gives the trivial base case.
    subst h0
    simp [absHitEvent]
  · have hn : 0 < n := Nat.pos_of_ne_zero h0
    let terminalTail : Set Ω := {ω | t / 3 ≤ |partialSum X n ω|}
    let hitAndTerminalSmall : Set Ω :=
      absHitEvent X n t ∩ {ω | |partialSum X n ω| < t / 3}
    let tailSup : ENNReal :=
      (Finset.Icc 1 n).sup fun k ↦ P {ω | t / 3 ≤ |partialSum X k ω|}
    have hsubset :
        absHitEvent X n t ⊆ terminalTail ∪ hitAndTerminalSmall := by
      intro ω hω
      by_cases hterminal : t / 3 ≤ |partialSum X n ω|
      · exact Or.inl hterminal
      · exact Or.inr ⟨hω, lt_of_not_ge hterminal⟩
    have hmeasure :
        P (absHitEvent X n t) ≤ P terminalTail + P hitAndTerminalSmall := by
      calc
        P (absHitEvent X n t) ≤ P (terminalTail ∪ hitAndTerminalSmall) := P.mono hsubset
        _ ≤ P terminalTail + P hitAndTerminalSmall := measure_union_le _ _
    have hterminal_le : P terminalTail ≤ tailSup := by
      dsimp [terminalTail, tailSup]
      let tailProb : ℕ → ENNReal := fun k ↦ P {ω | t / 3 ≤ |partialSum X k ω|}
      change tailProb n ≤ (Finset.Icc 1 n).sup tailProb
      exact Finset.le_sup (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hn, le_rfl⟩)
    have hsmall :
        P hitAndTerminalSmall ≤ (2 * tailSup) * P (absHitEvent X n t) := by
      simpa [hitAndTerminalSmall, tailSup] using
        measure_absHitEvent_inter_terminalSmall_le P X n hX_meas hX_indep hn
    have hhit_le_one : P (absHitEvent X n t) ≤ 1 := by
      calc
        P (absHitEvent X n t) ≤ P Set.univ := measure_mono (by intro ω _; simp)
        _ = 1 := by simp
    have hmult :
        (2 * tailSup) * P (absHitEvent X n t) ≤ (2 * tailSup) * 1 := by
      gcongr
    -- once the terminal-small part is controlled by `2 * tailSup`, the terminal
    -- tail itself contributes one more copy of `tailSup`, giving the factor `3`.
    calc
      P (absHitEvent X n t) ≤ P terminalTail + P hitAndTerminalSmall := hmeasure
      _ ≤ tailSup + (2 * tailSup) * P (absHitEvent X n t) := by
        exact add_le_add hterminal_le hsmall
      _ ≤ tailSup + (2 * tailSup) * 1 := by
        exact add_le_add le_rfl hmult
      _ = tailSup + 2 * tailSup := by rw [mul_one]
      _ = 3 * tailSup := by
        rw [show (3 : ENNReal) = 1 + 2 by norm_num, add_mul, one_mul]
      _ = 3 *
            (Finset.Icc 1 n).sup fun k ↦
              P {ω | t / 3 ≤ |partialSum X k ω|} := by
        rfl

section

open Filter Set
open scoped Topology

/-- For independent square-integrable variables with bounded variances, the variance of
a finite partial sum is at most the number of summands times the supremum of the variances. -/
private lemma partialSum_variance_le_sSup_mul
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_memLp : ∀ n, MemLp (X n) 2 P)
    (hX_var_bdd : BddAbove (Set.range fun n ↦ Var[X n; P]))
    (N : ℕ) :
    Var[partialSum X N; P] ≤ sSup (Set.range fun n ↦ Var[X n; P]) * (N : ℝ) := by
  -- Proof comment: restrict the independent sequence to the first `N` coordinates, rewrite the
  -- partial sum as a `Fin N`-indexed sum, and then use additivity of variance for finite
  -- independent sums.
  let Y : Fin N → Ω → ℝ := fun i ↦ X i.1
  have hY_memLp : ∀ i, MemLp (Y i) 2 P := by
    intro i
    exact hX_memLp i.1
  have hY_pairwise :
      ((Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise fun i j ↦ IndepFun (Y i) (Y j) P :=
    by
      intro i _ j _ hij
      exact (hX_indep.precomp Fin.val_injective).indepFun hij
  have hpartial_eq : partialSum X N = fun ω ↦ ∑ i : Fin N, Y i ω := by
    -- Proof comment: `partialSum` is the sum over `Finset.range N`.
    ext ω
    simpa [partialSum, Y] using (Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) N).symm
  have hsum_fun_eq : (∑ i : Fin N, Y i) = fun ω ↦ ∑ i : Fin N, Y i ω := by
    -- Proof comment: rewrite the sum of functions in explicit pointwise form.
    funext ω
    simp [Finset.sum_apply]
  have hsum_var : Var[partialSum X N; P] = ∑ i : Fin N, Var[Y i; P] := by
    -- Proof comment: variance additivity is available once the finite family is pairwise
    -- independent and square-integrable.
    rw [hpartial_eq, ← hsum_fun_eq]
    simpa using IndepFun.variance_sum (fun i _ ↦ hY_memLp i) hY_pairwise
  have hvar_le : ∀ i : Fin N, Var[Y i; P] ≤ sSup (Set.range fun n ↦ Var[X n; P]) := by
    intro i
    exact le_csSup hX_var_bdd (Set.mem_range_self i.1)
  have hsum_le :
      ∑ i : Fin N, Var[Y i; P] ≤ N * sSup (Set.range fun n ↦ Var[X n; P]) := by
    -- Proof comment: each summand is bounded by the common variance supremum.
    simpa [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i : Fin N ↦ Var[Y i; P])
        (sSup (Set.range fun n ↦ Var[X n; P])) (fun i _ ↦ hvar_le i)
  rw [hsum_var]
  simpa [mul_comm] using hsum_le

/-- The logarithm of a natural power of two, cast to the reals, is the exponent times the logarithm of two. -/
private lemma dyadic_log_pow_eq
    (k : ℕ) :
    Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  -- Proof comment: `Real.log_pow` applies directly once the dyadic natural power is cast to `ℝ`.
  rw [Nat.cast_pow]
  exact Real.log_pow (2 : ℝ) k

/-- The logarithm at the upper endpoint of dyadic block `m` is `(m + 1) * log 2`. -/
private lemma dyadic_log_eq
    (m : ℕ) :
    Real.log ((2 ^ (m + 1) : ℕ) : ℝ) = (m + 1 : ℝ) * Real.log 2 := by
  -- Proof comment: specialize the general dyadic logarithm identity to the shifted block index.
  rw [dyadic_log_pow_eq]
  norm_num

/-- At the upper dyadic endpoint, the squared normalization times `δ ^ 2` factors as
`δ ^ 2 * 2 ^ (m + 1) * (m + 1) ^ (1 + 2 * ε) * (log 2) ^ (1 + 2 * ε)`. -/
private lemma dyadic_normalization_sq
    {ε δ : ℝ} (m : ℕ) :
    (δ *
      (Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) *
        Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε))) ^ 2 =
      δ ^ 2 * ((((2 ^ (m + 1) : ℕ) : ℝ)) *
        (((m + 1 : ℝ) ^ (1 + 2 * ε)) * Real.rpow (Real.log 2) (1 + 2 * ε))) := by
  have hlog_nonneg : 0 ≤ Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) := by
    -- Proof comment: on a shifted dyadic block the logarithm is positive, hence nonnegative.
    rw [dyadic_log_eq]
    positivity
  have hrpow_sq :
      (Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε)) ^ 2 =
        Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 + 2 * ε) := by
    -- Proof comment: multiply the exponent `1 / 2 + ε` by `2` to recover `1 + 2 * ε`.
    calc
      (Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε)) ^ 2 =
          (Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε)) ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast]
        norm_num
      _ = Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) ((1 / 2 + ε) * 2) := by
        symm
        exact Real.rpow_mul hlog_nonneg (1 / 2 + ε) (2 : ℝ)
      _ = Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 + 2 * ε) := by
        congr 1
        ring
  have hscale_sq :
      (Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) *
          Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε)) ^ 2 =
        (((2 ^ (m + 1) : ℕ) : ℝ)) *
          (((m + 1 : ℝ) ^ (1 + 2 * ε)) * Real.rpow (Real.log 2) (1 + 2 * ε)) := by
    -- Proof comment: square the `sqrt` and `rpow` factors separately and then linearize the
    -- dyadic logarithm.
    rw [mul_pow, Real.sq_sqrt (by positivity), hrpow_sq, dyadic_log_eq]
    have hmul :
        (((m + 1 : ℝ) * Real.log 2) ^ (1 + 2 * ε)) =
          (m + 1 : ℝ) ^ (1 + 2 * ε) * (Real.log 2) ^ (1 + 2 * ε) := by
      simpa using (Real.mul_rpow (by positivity) (by positivity) :
        (((m + 1 : ℝ) * Real.log 2) ^ (1 + 2 * ε)) =
          (m + 1 : ℝ) ^ (1 + 2 * ε) * (Real.log 2) ^ (1 + 2 * ε))
    exact congrArg (fun t : ℝ ↦ (((2 ^ (m + 1) : ℕ) : ℝ)) * t) hmul
  -- Proof comment: the threshold factor `δ` now contributes only the scalar square `δ ^ 2`.
  rw [mul_pow, hscale_sq]

/-- The shifted p-series with exponent `1 + 2 * ε` is summable for `ε > 0` after any constant scaling. -/
private lemma shifted_p_series_summable
    {ε C : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ ↦ C / ((m + 1 : ℝ) ^ (1 + 2 * ε))) := by
  have hs :
      Summable (fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ (1 + 2 * ε))) := by
    -- Proof comment: this is the textbook `p`-series with exponent `1 + 2 * ε > 1`.
    refine
      ((Real.summable_one_div_nat_add_rpow 1 (1 + 2 * ε)).2 (by linarith)).congr ?_
    intro m
    rw [abs_of_nonneg]
    positivity
  -- Proof comment: multiplying a summable series by the constant prefactor preserves summability.
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs.mul_left C

/-- For `ε > 0`, the square-root logarithmic normalization at the upper endpoint
of a dyadic block with `m ≥ 1` is at most `sqrt 2 * 2 ^ (1 / 2 + ε)` times its value
at any index `n + 1` in the block. -/
private lemma dyadic_scale_le_block_scale
    {ε : ℝ} (hε : 0 < ε) {m n : ℕ}
    (hm : 1 ≤ m) (h_lower : 2 ^ m ≤ n + 1) (h_upper : n + 1 ≤ 2 ^ (m + 1)) :
    Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) *
        Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) ≤
      (Real.sqrt 2 * 2 ^ (1 / 2 + ε)) *
        (Real.sqrt (n + 1) * Real.rpow (Real.log (n + 1)) (1 / 2 + ε)) := by
  have hp_pos : 0 < (1 / 2 + ε : ℝ) := by
    linarith
  have hsqrt :
      Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (n + 1) := by
    have h_cast : (((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 2 * (n + 1 : ℝ) := by
      -- Proof comment: the upper dyadic endpoint is at most twice any index in the same dyadic
      -- block.
      calc
        (((2 ^ (m + 1) : ℕ) : ℝ)) = 2 * ((2 ^ m : ℕ) : ℝ) := by
          rw [pow_succ, Nat.cast_mul]
          ring
        _ ≤ 2 * (n + 1 : ℝ) := by
          gcongr
          exact_mod_cast h_lower
    calc
      Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) ≤ Real.sqrt (2 * (n + 1 : ℝ)) := Real.sqrt_le_sqrt h_cast
      _ = Real.sqrt 2 * Real.sqrt (n + 1) := by
        rw [Real.sqrt_mul (by positivity)]
  have hlog_nonneg : 0 ≤ Real.log (n + 1 : ℝ) := by
    have hpow_two : (2 : ℕ) ≤ 2 ^ m := by
      rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
      have hk : 1 ≤ 2 ^ k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) k)
      calc
        2 = 2 * 1 := by ring
        _ ≤ 2 * 2 ^ k := by gcongr
        _ = 2 ^ (1 + k) := by simp [pow_succ, Nat.mul_comm, Nat.add_comm]
    have h_lower_two : (2 : ℕ) ≤ n + 1 := le_trans hpow_two h_lower
    -- Proof comment: every index in a shifted dyadic block is at least `2`, so its logarithm is
    -- nonnegative.
    exact le_of_lt (Real.log_pos (by exact_mod_cast h_lower_two))
  have hlog_upper_bound :
      Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (n + 1 : ℝ) := by
    have hm_cast : (1 : ℝ) ≤ m := by
      exact_mod_cast hm
    have hm_succ_le : (m + 1 : ℝ) ≤ 2 * m := by
      linarith
    have hlog_lower : (m : ℝ) * Real.log 2 ≤ Real.log (n + 1 : ℝ) := by
      -- Proof comment: the lower dyadic endpoint lies below `n + 1`, so its logarithm does too.
      rw [← dyadic_log_pow_eq m]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h_lower)
    rw [dyadic_log_eq]
    calc
      (m + 1 : ℝ) * Real.log 2 ≤ (2 * m : ℝ) * Real.log 2 := by
        exact mul_le_mul_of_nonneg_right hm_succ_le (le_of_lt (Real.log_pos one_lt_two))
      _ = 2 * ((m : ℝ) * Real.log 2) := by
        ring
      _ ≤ 2 * Real.log (n + 1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left hlog_lower (by positivity)
  have hrpow :
      Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) ≤
        2 ^ (1 / 2 + ε) * Real.rpow (Real.log (n + 1 : ℝ)) (1 / 2 + ε) := by
    -- Proof comment: monotonicity of `x ↦ x^(1 / 2 + ε)` on `[0, ∞)` upgrades the logarithmic
    -- block comparison to the normalization factor.
    calc
      Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) ≤
          Real.rpow (2 * Real.log (n + 1 : ℝ)) (1 / 2 + ε) := by
        exact Real.rpow_le_rpow (by positivity) hlog_upper_bound hp_pos.le
      _ = 2 ^ (1 / 2 + ε) * Real.rpow (Real.log (n + 1 : ℝ)) (1 / 2 + ε) := by
        have hmul :
            ((2 * Real.log (n + 1 : ℝ)) ^ (1 / 2 + ε)) =
              2 ^ (1 / 2 + ε) * (Real.log (n + 1 : ℝ)) ^ (1 / 2 + ε) := by
          simpa using (Real.mul_rpow (by positivity) hlog_nonneg :
            ((2 * Real.log (n + 1 : ℝ)) ^ (1 / 2 + ε)) =
              2 ^ (1 / 2 + ε) * (Real.log (n + 1 : ℝ)) ^ (1 / 2 + ε))
        exact hmul
  have hdyadic_log_nonneg : 0 ≤ Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) := by
    rw [dyadic_log_eq]
    positivity
  have hdyadic_rpow_nonneg :
      0 ≤ Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) := by
    exact Real.rpow_nonneg hdyadic_log_nonneg _
  have hblock_nonneg : 0 ≤ Real.sqrt 2 * Real.sqrt (n + 1) := by
    positivity
  -- Proof comment: combine the square-root control and the logarithmic control, then regroup the
  -- scalar constants.
  calc
    Real.sqrt (((2 ^ (m + 1) : ℕ) : ℝ)) *
        Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) ≤
      (Real.sqrt 2 * Real.sqrt (n + 1)) *
        Real.rpow (Real.log (((2 ^ (m + 1) : ℕ) : ℝ))) (1 / 2 + ε) := by
      exact mul_le_mul_of_nonneg_right hsqrt hdyadic_rpow_nonneg
    _ ≤ (Real.sqrt 2 * Real.sqrt (n + 1)) *
        (2 ^ (1 / 2 + ε) * Real.rpow (Real.log (n + 1 : ℝ)) (1 / 2 + ε)) := by
      exact mul_le_mul_of_nonneg_left hrpow hblock_nonneg
    _ = (Real.sqrt 2 * 2 ^ (1 / 2 + ε)) *
          (Real.sqrt (n + 1) * Real.rpow (Real.log (n + 1)) (1 / 2 + ε)) := by
      ring

-- Proof sketch: pass to the dyadic subsequence `2^k`, apply Kolmogorov's maximal inequality to
-- the centered partial sums using the uniform variance bound, show the resulting probabilities are
-- summable, and conclude from Borel--Cantelli. A comparison between arbitrary `n` and the
-- neighboring dyadic block then gives the full limsup statement.
/-- For a jointly independent sequence of centered, square-integrable real random variables
with uniformly bounded variances, the limsup of `|Sₙ| / (sqrt n * (log n)^(1 / 2 + ε))`
is zero almost surely for each `ε > 0`, where `Sₙ = X₀ + ⋯ + Xₙ₋₁`. -/
theorem ae_limsup_partialSum_div_sqrt_log_eq_zero
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun X P)
    (hX_memLp : ∀ n, MemLp (X n) 2 P)
    (hX_mean_zero : ∀ n, P[X n] = 0)
    (hX_var_bdd : BddAbove (Set.range fun n ↦ Var[X n; P]))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P,
      limsup
        (fun n ↦
          |partialSum X (n + 1) ω| /
            (Real.sqrt (n + 1) *
              Real.rpow (Real.log (n + 1)) (1 / 2 + ε))) atTop = 0 := by
  let V : ℝ := sSup (Set.range fun n ↦ Var[X n; P])
  let L : ℕ → ℝ := fun n ↦ Real.sqrt n * Real.rpow (Real.log n) (1 / 2 + ε)
  have hvariance : ∀ N, Var[partialSum X N; P] ≤ V * (N : ℝ) := by
    intro N
    simpa [V] using partialSum_variance_le_sSup_mul P X hX_indep hX_memLp hX_var_bdd N
  have hp_pos : 0 < (1 / 2 + ε : ℝ) := by
    linarith
  let Cε : ℝ := Real.sqrt 2 * 2 ^ (1 / 2 + ε)
  let Ldyadic : ℕ → ℝ := fun n ↦ Real.sqrt n * Real.rpow (Real.log n) (1 / 2 + ε)
  let u : ℕ → Ω → ℝ := fun n ω ↦ |partialSum X (n + 1) ω| / Ldyadic (n + 1)
  let A : ℝ → ℕ → Set Ω := fun δ m ↦
    absHitEvent X (2 ^ (m + 1)) (δ * Ldyadic (2 ^ (m + 1)))
  have hV_nonneg : 0 ≤ V := by
    have hvar0_nonneg : 0 ≤ Var[X 0; P] := by
      simpa using variance_nonneg (X 0) P
    exact hvar0_nonneg.trans <| by
      simpa [V] using
        (le_csSup hX_var_bdd (Set.mem_range_self 0) : Var[X 0; P] ≤
          sSup (Set.range fun n ↦ Var[X n; P]))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2rpow_pos : 0 < Real.rpow (Real.log 2) (1 + 2 * ε) := by
    exact Real.rpow_pos_of_pos hlog2_pos _
  have hboundδ :
      ∀ {δ : ℝ}, 0 < δ → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, u n ω ≤ Cε * δ := by
    intro δ hδ
    let g : ℕ → ℝ := fun m ↦
      (V / (δ ^ 2 * Real.rpow (Real.log 2) (1 + 2 * ε))) /
        ((m + 1 : ℝ) ^ (1 + 2 * ε))
    have hg_nonneg : ∀ m, 0 ≤ g m := by
      intro m
      dsimp [g]
      positivity
    have hg_summable : Summable g := by
      -- Proof comment: the dyadic maximal-inequality majorant is exactly a shifted p-series.
      simpa [g] using
        shifted_p_series_summable
          (ε := ε)
          (C := V / (δ ^ 2 * Real.rpow (Real.log 2) (1 + 2 * ε)))
          hε
    have hprob : ∀ m, P (A δ m) ≤ ENNReal.ofReal (g m) := by
      intro m
      have hLdyadic_pos : 0 < Ldyadic (2 ^ (m + 1)) := by
        -- Proof comment: the dyadic normalization is strictly positive because the block index is
        -- at least `2`, so both the square-root and logarithmic factors are positive.
        dsimp [Ldyadic]
        have hlog_pos : 0 < Real.log (((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [dyadic_log_eq]
          positivity
        positivity
      have hkolmogorov :
          P (A δ m) ≤
            ENNReal.ofReal
              (Var[partialSum X (2 ^ (m + 1)); P] /
                (δ * Ldyadic (2 ^ (m + 1))) ^ 2) := by
        -- Proof comment: apply Kolmogorov's maximal inequality on the dyadic prefix.
        simpa [A] using
          ProbabilityTheory.measure_absHitEvent_le_kolmogorov
            P X (2 ^ (m + 1))
            (hX_indep.precomp Fin.val_injective)
            (fun k hk ↦ hX_mean_zero k)
            (fun k hk ↦ hX_memLp k)
            (show 0 < δ * Ldyadic (2 ^ (m + 1)) by positivity)
      calc
        P (A δ m) ≤
            ENNReal.ofReal
              (Var[partialSum X (2 ^ (m + 1)); P] /
                (δ * Ldyadic (2 ^ (m + 1))) ^ 2) := hkolmogorov
        _ ≤ ENNReal.ofReal
              ((V * (((2 ^ (m + 1) : ℕ) : ℝ))) /
                (δ * Ldyadic (2 ^ (m + 1))) ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          exact div_le_div_of_nonneg_right
            (hvariance (2 ^ (m + 1)))
            (sq_nonneg _)
        _ = ENNReal.ofReal (g m) := by
          -- Proof comment: expand the dyadic normalization square and cancel the dyadic block
          -- size, leaving the textbook p-series denominator.
          rw [dyadic_normalization_sq (ε := ε) (δ := δ) m]
          have hpow_pos : 0 < (((2 ^ (m + 1) : ℕ) : ℝ)) := by
            positivity
          have hm_pow_pos : 0 < (m + 1 : ℝ) ^ (1 + 2 * ε) := by
            positivity
          dsimp [g]
          congr 1
          field_simp [hpow_pos.ne', hδ.ne', hm_pow_pos.ne', hlog2rpow_pos.ne']
    have htsum_lt_top : (∑' m, P (A δ m)) < ⊤ := by
      -- Proof comment: compare the finite partial sums of the event probabilities with the
      -- convergent p-series majorant, then pass to the limit.
      have hpartial :
          ∀ N, ∑ m ∈ Finset.range N, P (A δ m) ≤ ENNReal.ofReal (∑' m, g m) := by
        intro N
        calc
          ∑ m ∈ Finset.range N, P (A δ m) ≤
              ∑ m ∈ Finset.range N, ENNReal.ofReal (g m) := by
            gcongr with m hm
            exact hprob m
          _ = ENNReal.ofReal (∑ m ∈ Finset.range N, g m) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun m hm ↦ hg_nonneg m]
          _ ≤ ENNReal.ofReal (∑' m, g m) := by
            apply ENNReal.ofReal_le_ofReal
            exact sum_le_hasSum (Finset.range N) (fun m hm ↦ hg_nonneg m) hg_summable.hasSum
      exact
        (le_of_tendsto_of_tendsto'
          (ENNReal.tendsto_nat_tsum (fun m ↦ P (A δ m)))
          tendsto_const_nhds hpartial).trans_lt ENNReal.ofReal_lt_top
    have hae_not_mem : ∀ᵐ ω ∂P, ∀ᶠ m in atTop, ω ∉ A δ m :=
      MeasureTheory.ae_eventually_notMem htsum_lt_top.ne
    filter_upwards [hae_not_mem] with ω hω
    rcases Filter.eventually_atTop.1 hω with ⟨M, hM⟩
    refine Filter.eventually_atTop.2 ?_
    refine ⟨2 ^ M, fun n hn ↦ ?_⟩
    let m : ℕ := Nat.log2 (n + 1)
    have hm_ge_M : M ≤ m := by
      -- Proof comment: once `n` lies past the dyadic threshold `2^M`, its dyadic block index is
      -- at least `M`.
      apply (Nat.le_log2 (Nat.succ_ne_zero n)).2
      exact le_trans hn (Nat.le_succ n)
    have hm_one : 1 ≤ m := by
      -- Proof comment: the eventual lower cutoff also removes the exceptional index `n = 0`.
      apply (Nat.le_log2 (Nat.succ_ne_zero n)).2
      have hpow_one : 1 ≤ 2 ^ M := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) M)
      have hn_one : 1 ≤ n := le_trans hpow_one hn
      simpa using Nat.succ_le_succ hn_one
    have h_lower : 2 ^ m ≤ n + 1 := Nat.log2_self_le (Nat.succ_ne_zero n)
    have h_upper : n + 1 ≤ 2 ^ (m + 1) := (Nat.lt_log2_self (n := n + 1)).le
    have hk_mem : n + 1 ∈ Finset.Icc 1 (2 ^ (m + 1)) := by
      refine Finset.mem_Icc.mpr ⟨?_, h_upper⟩
      have hpow_one : 1 ≤ 2 ^ m := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) m)
      exact le_trans hpow_one h_lower
    have hthreshold_lt : |partialSum X (n + 1) ω| < δ * Ldyadic (2 ^ (m + 1)) := by
      apply lt_of_not_ge
      intro hge
      exact hM m hm_ge_M ⟨n + 1, hk_mem, hge⟩
    have hLn_pos : 0 < Ldyadic (n + 1) := by
      -- Proof comment: every sufficiently large interior block index has strictly positive
      -- normalization.
      dsimp [Ldyadic]
      have hpow_two : (2 : ℕ) ≤ 2 ^ m := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_one
        rw [hk]
        have hk : 1 ≤ 2 ^ k := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) k)
        calc
          2 = 2 * 1 := by ring
          _ ≤ 2 * 2 ^ k := by gcongr
          _ = 2 ^ (1 + k) := by simp [pow_succ, Nat.mul_comm, Nat.add_comm]
      have htwo : (2 : ℕ) ≤ n + 1 := le_trans hpow_two h_lower
      have hlog_pos : 0 < Real.log (((n + 1 : ℕ) : ℝ)) := by
        exact Real.log_pos (by exact_mod_cast htwo)
      have hsqrt_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ)) := by
        exact Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos n)
      have hrpow_pos :
          0 < Real.rpow (Real.log (((n + 1 : ℕ) : ℝ))) (1 / 2 + ε) := by
        exact Real.rpow_pos_of_pos hlog_pos _
      exact mul_pos hsqrt_pos hrpow_pos
    have hscale :
        Ldyadic (2 ^ (m + 1)) ≤ Cε * Ldyadic (n + 1) := by
      -- Proof comment: compare the dyadic normalization with the normalization at an interior
      -- point of the same dyadic block.
      simpa [Ldyadic, Cε] using
        dyadic_scale_le_block_scale (ε := ε) hε hm_one h_lower h_upper
    calc
      u n ω = |partialSum X (n + 1) ω| / Ldyadic (n + 1) := by
        rfl
      _ ≤ (δ * Ldyadic (2 ^ (m + 1))) / Ldyadic (n + 1) := by
        exact div_le_div_of_nonneg_right hthreshold_lt.le hLn_pos.le
      _ ≤ (δ * (Cε * Ldyadic (n + 1))) / Ldyadic (n + 1) := by
        gcongr
      _ = Cε * δ := by
        field_simp [hLn_pos.ne']
  have hrecip :
      ∀ j : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, u n ω ≤ Cε / (((j + 1 : ℕ) : ℝ)) := by
    intro j
    -- Proof comment: specialize the fixed-threshold bound to the reciprocal thresholds
    -- `δⱼ = (j + 1)⁻¹`.
    simpa [div_eq_mul_inv, Cε, mul_assoc, mul_left_comm, mul_comm] using
      (hboundδ
        (δ := ((j + 1 : ℕ) : ℝ)⁻¹)
        (show 0 < (((j + 1 : ℕ) : ℝ)⁻¹) by positivity))
  have hall :
      ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ n in atTop, u n ω ≤ Cε / (((j + 1 : ℕ) : ℝ)) := by
    -- Proof comment: intersect the reciprocal-threshold estimates over the countable family `j`.
    exact MeasureTheory.ae_all_iff.2 hrecip
  have hCzero : Tendsto (fun j : ℕ ↦ Cε / (((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    -- Proof comment: the reciprocal thresholds tend to `0`, so pathwise eventual control at each
    -- reciprocal threshold is enough to prove convergence.
    simpa only [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat Cε).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hall] with ω hω
  have hω_tendsto : Tendsto (fun n : ℕ ↦ u n ω) atTop (𝓝 0) := by
    -- Proof comment: use the reciprocal-threshold eventual bounds as the neighborhood basis at
    -- `0` and combine them with the nonnegativity of the normalized sequence.
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro z hz
      exact Filter.Eventually.of_forall fun n ↦ by
        have hu_nonneg : 0 ≤ u n ω := by
          dsimp [u, Ldyadic]
          positivity
        exact lt_of_lt_of_le hz hu_nonneg
    · intro z hz
      rcases Filter.eventually_atTop.1 (hCzero.eventually (Iio_mem_nhds hz)) with ⟨j, hj⟩
      exact (hω j).mono fun n hn ↦ lt_of_le_of_lt hn (hj j le_rfl)
  -- Proof comment: after upgrading the dyadic control to pathwise convergence of the normalized
  -- sequence, the `limsup` identity is immediate.
  simpa [u, Ldyadic] using hω_tendsto.limsup_eq

end

end ProbabilityTheory
