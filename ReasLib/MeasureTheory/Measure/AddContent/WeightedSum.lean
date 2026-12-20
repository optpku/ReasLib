/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.AddContent
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Countable weighted sums of additive contents

A sequence of extended nonnegative real-valued contents on a fixed family of
sets can be combined pointwise with nonnegative real weights. The resulting
sum is again an additive content, with finite additivity following by
interchanging the sum over disjoint sets with the sum over contents.
The construction preserves σ-subadditivity when each summand has it.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.AddContent

variable {Ω : Type*} {C : Set (Set Ω)}

-- Every summand vanishes on the empty set.
private theorem weightedSum_empty (w : ℕ → NNReal) (m : ℕ → AddContent ℝ≥0∞ C) :
    (∑' n, (w n : ℝ≥0∞) * m n ∅) = 0 := by
  simp

-- Apply finite additivity termwise, then exchange the finite and infinite sums.
private theorem weightedSum_sUnion (w : ℕ → NNReal) (m : ℕ → AddContent ℝ≥0∞ C)
    (I : Finset (Set Ω)) (hI : ↑I ⊆ C)
    (h_dis : PairwiseDisjoint (I : Set (Set Ω)) id)
    (h_mem : ⋃₀ ↑I ∈ C) :
    (∑' n, (w n : ℝ≥0∞) * m n (⋃₀ ↑I)) =
      ∑ s ∈ I, (∑' n, (w n : ℝ≥0∞) * m n s) := by
  calc
    ∑' n, (w n : ℝ≥0∞) * m n (⋃₀ ↑I)
      = ∑' n, ∑ s ∈ I, (w n : ℝ≥0∞) * m n s := by
          refine tsum_congr fun n ↦ ?_
          rw [addContent_sUnion hI h_dis h_mem, Finset.mul_sum]
    _ = ∑ s ∈ I, ∑' n, (w n : ℝ≥0∞) * m n s := by
          rw [Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]

/-- A countable nonnegative linear combination of additive contents on a family of sets
is an additive content on the same family. -/
noncomputable def weightedSum (w : ℕ → NNReal) (m : ℕ → AddContent ℝ≥0∞ C) :
    AddContent ℝ≥0∞ C where
  toFun s := ∑' n, (w n : ℝ≥0∞) * m n s
  empty' := weightedSum_empty w m
  sUnion' := weightedSum_sUnion w m

/-- The value of a weighted sum of additive contents on any set is the series of
the weighted values on that set. -/
theorem weightedSum_apply (w : ℕ → NNReal) (m : ℕ → AddContent ℝ≥0∞ C) (s : Set Ω) :
    weightedSum w m s = ∑' n, (w n : ℝ≥0∞) * m n s := by
  unfold weightedSum
  rfl

/-- A countable nonnegative linear combination of σ-subadditive additive contents on the
same family of sets is σ-subadditive. -/
theorem isSigmaSubadditive_weightedSum (w : ℕ → NNReal) (m : ℕ → AddContent ℝ≥0∞ C)
    (hm : ∀ n, (m n).IsSigmaSubadditive) :
    (weightedSum w m).IsSigmaSubadditive := by
  intro f hf hUnion
  -- Apply σ-subadditivity termwise, then commute the two nonnegative series.
  calc
    weightedSum w m (⋃ i, f i)
      = ∑' n, (w n : ℝ≥0∞) * m n (⋃ i, f i) := weightedSum_apply w m _
    _ ≤ ∑' n, (w n : ℝ≥0∞) * ∑' i, m n (f i) :=
          ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (hm n hf hUnion) _
    _ = ∑' n, ∑' i, (w n : ℝ≥0∞) * m n (f i) := by
          refine tsum_congr fun n ↦ ?_
          rw [← ENNReal.tsum_mul_left]
    _ = ∑' i, ∑' n, (w n : ℝ≥0∞) * m n (f i) := ENNReal.tsum_comm
    _ = ∑' i, weightedSum w m (f i) :=
          tsum_congr fun i ↦ (weightedSum_apply w m (f i)).symm

end MeasureTheory.AddContent
