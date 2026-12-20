/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Order.RealHalfLine
public import Mathlib.Topology.UrysohnsBounded

import Mathlib.Tactic.NormNum

/-!
# Nonseparability of bounded continuous functions on the half-line

The space of bounded continuous real-valued functions on `[0, ∞)` is
nonseparable in the supremum norm. Urysohn's lemma assigns to each subset
of the natural numbers a function that takes value zero on that subset
and one on its complement at the sampled integer points. Distinct subsets
give functions at distance at least one, so the open balls of radius one
half about these functions form an uncountable disjoint family.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13,
  Section 1.
-/

public section

open scoped BoundedContinuousFunction
open Set Metric Real.HalfLine

namespace BoundedContinuousFunction

noncomputable section

/-- Every sampled subset of `ℕ` is closed in `Set.Ici (0 : ℝ)`. -/
private lemma isClosed_natCast_image (s : Set ℕ) : IsClosed (natCast '' s) := by
  -- Closed embeddings send closed sets to closed sets, and subsets of `ℕ` are closed.
  exact isClosedEmbedding_natCast.isClosedMap _ (isClosed_discrete s)

/-- The images of a subset of `ℕ` and of its complement are disjoint. -/
private lemma disjoint_natCast_image_compl (s : Set ℕ) :
    Disjoint (natCast '' s) (natCast '' sᶜ) :=
  Set.disjoint_image_of_injective isClosedEmbedding_natCast.injective disjoint_compl_right

/-- Urysohn's lemma codes a subset of `ℕ` by a bounded continuous
function that is `0` on the sampled set and `1` on the sampled complement. -/
private def subsetCode (s : Set ℕ) : (Set.Ici (0 : ℝ)) →ᵇ ℝ :=
  Classical.choose <|
    exists_bounded_zero_one_of_closed
      (isClosed_natCast_image s)
      (isClosed_natCast_image sᶜ)
      (disjoint_natCast_image_compl s)

/-- The code of a subset is zero at its sampled points and one at all other sampled points. -/
private lemma subsetCode_spec (s : Set ℕ) :
    EqOn (subsetCode s) 0 (natCast '' s) ∧
      EqOn (subsetCode s) 1 (natCast '' sᶜ) := by
  have hspec :=
    Classical.choose_spec
      (exists_bounded_zero_one_of_closed
        (isClosed_natCast_image s)
        (isClosed_natCast_image sᶜ)
        (disjoint_natCast_image_compl s))
  exact ⟨by simpa [subsetCode] using hspec.1, by simpa [subsetCode] using hspec.2.1⟩

/-- Different subsets of `ℕ` produce bounded continuous functions at
distance at least `1`. -/
private lemma one_le_dist_subsetCode {s t : Set ℕ} (hst : s ≠ t) :
    1 ≤ dist (subsetCode s) (subsetCode t) := by
  classical
  -- Pick a natural number where the two subsets disagree.
  have hdiff : ∃ n, (n ∈ s ∧ n ∉ t) ∨ (n ∈ t ∧ n ∉ s) := by
    by_contra hNoDiff
    apply hst
    ext n
    by_cases hs : n ∈ s
    · by_cases ht : n ∈ t
      · simp [hs, ht]
      · exfalso
        exact hNoDiff ⟨n, Or.inl ⟨hs, ht⟩⟩
    · by_cases ht : n ∈ t
      · exfalso
        exact hNoDiff ⟨n, Or.inr ⟨ht, hs⟩⟩
      · simp [hs, ht]
  rcases hdiff with ⟨n, hst' | hts'⟩
  · rcases hst' with ⟨hs, hnt⟩
    have hsSpec := (subsetCode_spec s).1 ⟨n, hs, rfl⟩
    have htSpec := (subsetCode_spec t).2 ⟨n, hnt, rfl⟩
    -- Evaluating at the witness point transfers a pointwise distance lower bound to the sup norm.
    calc
      1 =
          dist ((subsetCode s) (natCast n))
            ((subsetCode t) (natCast n)) := by
        rw [hsSpec, htSpec]
        norm_num
      _ ≤ dist (subsetCode s) (subsetCode t) := by
        simpa using
          (BoundedContinuousFunction.dist_coe_le_dist
            (f := subsetCode s) (g := subsetCode t) (x := natCast n))
  · rcases hts' with ⟨ht, hns⟩
    have hsSpec := (subsetCode_spec s).2 ⟨n, hns, rfl⟩
    have htSpec := (subsetCode_spec t).1 ⟨n, ht, rfl⟩
    -- The symmetric-difference witness gives the same estimate with the roles reversed.
    calc
      1 =
          dist ((subsetCode s) (natCast n))
            ((subsetCode t) (natCast n)) := by
        rw [hsSpec, htSpec]
        norm_num
      _ ≤ dist (subsetCode s) (subsetCode t) := by
        simpa using
          (BoundedContinuousFunction.dist_coe_le_dist
            (f := subsetCode s) (g := subsetCode t) (x := natCast n))

/-- The powerset of `ℕ` is not countable. -/
private lemma not_countable_setNat : ¬ Countable (Set ℕ) := by
  -- Countability would give an injection into `ℕ`, contradicting Cantor's theorem.
  intro hCountable
  rcases @Countable.exists_injective_nat (Set ℕ) hCountable with ⟨f, hf⟩
  exact Function.cantor_injective f hf

/-- The supremum-norm space of bounded continuous real-valued
functions on `[0, ∞)` is not separable. -/
theorem not_separable_Ici :
    ¬ TopologicalSpace.SeparableSpace ((Set.Ici (0 : ℝ)) →ᵇ ℝ) := by
  intro hSeparable
  apply not_countable_setNat
  -- The open half-unit balls around the codes form a disjoint nonempty family.
  refine @Pairwise.countable_of_isOpen_disjoint _ _ hSeparable (Set ℕ)
    (fun s ↦ ball (subsetCode s) (1 / 2)) ?_ (fun _ ↦ isOpen_ball) ?_
  · intro s t hst
    apply Metric.ball_disjoint_ball
    calc
      (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      _ ≤ dist (subsetCode s) (subsetCode t) := one_le_dist_subsetCode hst
  · intro s
    exact nonempty_ball.2 (by norm_num)

end

end BoundedContinuousFunction
