/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalInvariantGraph.ExplicitContraction.MetricFiberLengthOneExtraction

/-!
# Norm bounds for ordered-partition sums

Each summand of a higher composition derivative evaluates a continuous
multilinear map on vectors indexed by the block sizes of an ordered finite
partition. An operator norm bound `A` and a common slot bound `B` give a
bound of `A * B ^ c.length` for the summand indexed by `c`.

Excluding the single-block partition lets the sum be estimated using inner
derivatives of lower order. Also excluding the all-singleton partition
allows lower-order bounds for the outer derivatives.
-/

public section

open scoped BigOperators ContDiff NNReal

namespace LocalInvariantGraph

/-- A multilinear evaluation is bounded by its operator norm times a common
bound for all slot vectors. -/
theorem norm_partitionEvaluation_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ} (c : OrderedFinpartition r)
    (jet : ∀ k : ℕ, E [×k]→L[ℝ] F) (v : ℕ → E) (A B : ℝ≥0)
    (hjet : ‖jet c.length‖ ≤ A)
    (hv : ∀ j : Fin c.length, ‖v (c.partSize j)‖ ≤ B) :
    ‖jet c.length (fun j ↦ v (c.partSize j))‖ ≤ (A : ℝ) * (B : ℝ) ^ c.length := by
  have hproduct : (∏ j : Fin c.length, ‖v (c.partSize j)‖) ≤
      ∏ _j : Fin c.length, (B : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro j _
      exact norm_nonneg _
    · intro j _
      exact hv j
  calc
    _ ≤ ‖jet c.length‖ * ∏ j : Fin c.length, ‖v (c.partSize j)‖ :=
      (jet c.length).le_opNorm _
    _ ≤ (A : ℝ) * ∏ _j : Fin c.length, (B : ℝ) :=
      mul_le_mul hjet hproduct (Finset.prod_nonneg (fun j _ ↦ norm_nonneg _)) A.coe_nonneg
    _ = _ := by simp

/-- The sum over ordered finpartitions excluding the single-block branch is
bounded by the corresponding sum of products of uniform outer and inner bounds. -/
theorem norm_nonSingleBlockSum_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (jet : ∀ k : ℕ, E [×k]→L[ℝ] F) (v : ℕ → E) (A B : ℝ≥0)
    (hjet : ∀ k, k ≤ r → ‖jet k‖ ≤ A)
    (hv : ∀ k, 0 < k → k < r → ‖v k‖ ≤ B) :
    ‖∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition r ↦ c.length ≠ 1)),
        jet c.length (fun j ↦ v (c.partSize j))‖ ≤
      ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition r ↦ c.length ≠ 1)),
        (A : ℝ) * (B : ℝ) ^ c.length := by
  classical
  calc
    _ ≤ ∑ c ∈ (Finset.univ.filter (fun c : OrderedFinpartition r ↦ c.length ≠ 1)),
        ‖jet c.length (fun j ↦ v (c.partSize j))‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c hc
      have hlen := (Finset.mem_filter.mp hc).2
      apply norm_partitionEvaluation_le c jet v A B (hjet c.length c.length_le)
      intro j
      exact hv (c.partSize j) (c.partSize_pos j)
        (orderedFinpartition_partSize_lt_of_length_ne_one c hlen j)

/-- The ordered-finpartition sum with both extreme branches removed is bounded
by the corresponding sum of products of bounds for orders below `r`. -/
theorem norm_mixedPartitionSum_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (jet : ∀ k : ℕ, E [×k]→L[ℝ] F) (v : ℕ → E) (A B : ℝ≥0)
    (hjet : ∀ k, k < r → ‖jet k‖ ≤ A)
    (hv : ∀ k, 0 < k → k < r → ‖v k‖ ≤ B) :
    ‖∑ c ∈ (Finset.univ.filter
        (fun c : OrderedFinpartition r ↦ c.length ≠ r ∧ c.length ≠ 1)),
        jet c.length (fun j ↦ v (c.partSize j))‖ ≤
      ∑ c ∈ (Finset.univ.filter
        (fun c : OrderedFinpartition r ↦ c.length ≠ r ∧ c.length ≠ 1)),
        (A : ℝ) * (B : ℝ) ^ c.length := by
  classical
  calc
    _ ≤ ∑ c ∈ (Finset.univ.filter
        (fun c : OrderedFinpartition r ↦ c.length ≠ r ∧ c.length ≠ 1)),
        ‖jet c.length (fun j ↦ v (c.partSize j))‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c hc
      have hlen := (Finset.mem_filter.mp hc).2
      apply norm_partitionEvaluation_le c jet v A B
        (hjet c.length (lt_of_le_of_ne c.length_le hlen.1))
      intro j
      exact hv (c.partSize j) (c.partSize_pos j)
        (orderedFinpartition_partSize_lt_of_length_ne_one c hlen.2 j)

end LocalInvariantGraph
