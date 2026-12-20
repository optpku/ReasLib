/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import ReasLib.Probability.Process.Stationary

import ReasLib.Probability.Independence.Blocks
import ReasLib.Probability.Independence.BlockSums

/-!
# Partial sums of integer increments

At time `n` the walk is the sum of the first `n` increments. The walk starts
at zero, and differences between two times are sums over the intervening
block of increments.

Measurable increments give measurable positions. Independent increments give
independent block sums, and identically distributed independent increments
make the law of each block sum depend only on its length.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The integer partial-sum walk of `Y` has position `∑ i < n, Y i ω` at time `n`
and sample point `ω`. -/
@[expose]
def randomWalkProcess (Y : ℕ → Ω → ℤ) : ℕ → Ω → ℤ :=
  fun n ω ↦ Finset.sum (Finset.range n) fun i ↦ Y i ω

/-- At time `n`, the partial-sum walk of `Y` sums the increments with indices below `n`. -/
theorem randomWalkProcess_apply (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randomWalkProcess Y n ω = Finset.sum (Finset.range n) fun i ↦ Y i ω := rfl

/-- The canonical random-walk process associated with `Y` starts at the origin. -/
theorem randomWalkProcess_zero (Y : ℕ → Ω → ℤ) :
    randomWalkProcess Y 0 = 0 := by
  ext ω
  -- Proof comment: the time-`0` partial sum is the empty sum.
  simp [randomWalkProcess_apply]

-- Proof sketch: compare the two consecutive partial sums; the `Finset.range (n + 1)` sum differs
-- from the `Finset.range n` sum by exactly the last term `Y n`.
/-- The one-step increment of the partial-sum walk is the original increment `Y n`. -/
theorem randomWalkProcess_increment (Y : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    randomWalkProcess Y (n + 1) ω - randomWalkProcess Y n ω = Y n ω := by
  -- Proof comment: expand the later partial sum by its last summand and cancel the common prefix.
  rw [randomWalkProcess_apply, randomWalkProcess_apply, Finset.sum_range_succ]
  simp

/-- The difference between positions at times `k ≤ n` sums the increments with indices
in the half-open interval `[k, n)`. -/
theorem randomWalkProcess_sub_eq_sum_Ico (Y : ℕ → Ω → ℤ)
    {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    randomWalkProcess Y n ω - randomWalkProcess Y k ω =
      ∑ j ∈ Finset.Ico k n, Y j ω := by
  rw [randomWalkProcess_apply, randomWalkProcess_apply]
  exact (Finset.sum_Ico_eq_sub (fun j ↦ Y j ω) hk).symm

/-- Adding `k` increments after time `n` splits the partial sum into its prefix and the
length-`k` tail started at `n`. -/
theorem randomWalkProcess_add (X : ℕ → Ω → ℤ) (n k : ℕ) (ω : Ω) :
    randomWalkProcess X (n + k) ω = randomWalkProcess X n ω +
      randomWalkProcess (fun j ω' ↦ X (n + j) ω') k ω := by
  simp [randomWalkProcess, Finset.sum_range_add]

/-- Casting consecutive integer partial sums to `ℝ` preserves their increment. -/
theorem randomWalkProcess_real_increment (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    (randomWalkProcess X (n + 1) ω : ℝ) - (randomWalkProcess X n ω : ℝ) =
      (X n ω : ℝ) := by
  exact_mod_cast randomWalkProcess_increment X n ω

/-- The increment of an integer partial-sum walk from `m` to `m + n` is the sum of the
`n` steps starting at index `m`. -/
theorem randomWalkProcess_blockIncrement
    (ξ : ℕ → Ω → ℤ) (m n : ℕ) (ω : Ω) :
    randomWalkProcess ξ (m + n) ω - randomWalkProcess ξ m ω =
      Finset.sum (Finset.range n) fun i ↦ ξ (m + i) ω := by
  -- Proof comment: expand the partial sum up to `m + n` and cancel the initial prefix of length
  -- `m`.
  rw [randomWalkProcess_apply, randomWalkProcess_apply, Finset.sum_range_add]
  simp

variable [MeasurableSpace Ω]

/-- Each finite partial sum is measurable when all integer increments are measurable. -/
theorem measurable_random_walk_partial_sum (X : ℕ → Ω → ℤ)
    (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (randomWalkProcess X n) := by
  change Measurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)
  exact Finset.measurable_sum (Finset.range n) fun i _ ↦ hX_meas i

/-- Casting a measurable integer increment to `ℝ` gives a measurable function. -/
theorem measurable_stepReal (X : ℕ → Ω → ℤ) (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (fun ω ↦ ((X n ω : ℤ) : ℝ)) := by
  fun_prop

/-- The partial-sum walk of jointly independent, almost everywhere measurable integer-valued
increments has independent increments. -/
theorem randomWalkProcess_hasIndepIncrements
    (P : Measure Ω) (Y : ℕ → Ω → ℤ) (hY_indep : iIndepFun Y P)
    (hY_aemeas : ∀ n, AEMeasurable (Y n) P) :
    HasIndepIncrements (randomWalkProcess Y) P := by
  let Ym : ℕ → Ω → ℤ := fun n ↦ (hY_aemeas n).mk (Y n)
  have hYm_eq : ∀ n, Y n =ᵐ[P] Ym n := by
    intro n
    simpa [Ym] using (hY_aemeas n).ae_eq_mk
  have hYm_meas : ∀ n, Measurable (Ym n) := by
    intro n
    simpa [Ym] using (hY_aemeas n).measurable_mk
  have hYm_indep : iIndepFun Ym P := by
    -- Proof comment: independence is stable under almost-everywhere replacement of coordinates.
    exact hY_indep.congr hYm_eq
  have h_all_eq : ∀ᵐ ω ∂P, ∀ n, Y n ω = Ym n ω := by
    -- Proof comment: we use one full-measure event on which every coordinate agrees with its
    -- measurable modification.
    simpa [Filter.EventuallyEq] using (ae_all_iff.2 hYm_eq)
  refine HasIndepIncrements.of_nat ?_
  intro t ht _
  let I : ℕ → Set ℕ := fun i ↦ (Finset.Ico (t i) (t (i + 1)) : Set ℕ)
  have h_disjoint : Pairwise fun i j ↦ Disjoint (I i) (I j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hij'
    · refine Set.disjoint_left.mpr ?_
      intro x hxI hxJ
      have hxI' : t i ≤ x ∧ x < t (i + 1) := by
        simpa [I] using hxI
      have hxJ' : t j ≤ x ∧ x < t (j + 1) := by
        simpa [I] using hxJ
      have hle : t (i + 1) ≤ t j := ht (Nat.succ_le_of_lt hij')
      exact not_lt_of_ge (le_trans hle hxJ'.1) hxI'.2
    · refine Set.disjoint_left.mpr ?_
      intro x hxI hxJ
      have hxI' : t i ≤ x ∧ x < t (i + 1) := by
        simpa [I] using hxI
      have hxJ' : t j ≤ x ∧ x < t (j + 1) := by
        simpa [I] using hxJ
      have hle : t (j + 1) ≤ t i := ht (Nat.succ_le_of_lt hij')
      exact not_lt_of_ge (le_trans hle hxI'.1) hxJ'.2
  have h_blocks :
      iIndepFun (fun i ω (j : I i) ↦ Ym j ω) P :=
    iIndepFun_block_of_pairwise_disjoint_blocks P Ym I h_disjoint hYm_indep hYm_meas
  let blockSum := fun i (f : (j : I i) → ℤ) =>
    Finset.sum (Finset.attach (Finset.Ico (t i) (t (i + 1)))) fun j ↦
      f j
  have h_blockSum_meas : ∀ i, Measurable (blockSum i) := by
    intro i
    -- Proof comment: the block sum is a finite sum of measurable coordinate evaluations.
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact measurable_pi_apply j
  have h_blockSum_indep :
      iIndepFun (fun i ω ↦ blockSum i (fun j : I i ↦ Ym j ω)) P :=
    h_blocks.comp blockSum h_blockSum_meas
  have h_blockSum_eq :
      ∀ i ω,
        blockSum i (fun j : I i ↦ Ym j ω) =
          Finset.sum (Finset.Ico (t i) (t (i + 1))) (fun j ↦ Ym j ω) := by
    intro i ω
    -- Proof comment: summing over the attached block subtype is the same as summing over the
    -- underlying `Ico` index set.
    simpa [blockSum] using
      (Finset.sum_attach (s := Finset.Ico (t i) (t (i + 1))) (f := fun j ↦ Ym j ω))
  have h_incrementYm_eq :
      ∀ i ω,
        randomWalkProcess Ym (t (i + 1)) ω - randomWalkProcess Ym (t i) ω =
          blockSum i (fun j : I i ↦ Ym j ω) := by
    intro i ω
    -- Proof comment: the increment equals the sum over the disjoint block `Ico (t i) (t (i+1))`.
    rw [h_blockSum_eq]
    exact randomWalkProcess_sub_eq_sum_Ico Ym (ht (Nat.le_succ i)) ω
  have hYm_increment_indep :
      iIndepFun
        (fun i ω ↦ randomWalkProcess Ym (t (i + 1)) ω - randomWalkProcess Ym (t i) ω) P := by
    -- Proof comment: transport independence from the block sums to the increment family of the
    -- measurable modification.
    exact h_blockSum_indep.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦
      (h_incrementYm_eq i ω).symm
  have h_partial_eq :
      ∀ n, randomWalkProcess Ym n =ᵐ[P] randomWalkProcess Y n := by
    intro n
    filter_upwards [h_all_eq] with ω hω
    -- Proof comment: on the full-measure agreement set, the finite partial sums coincide termwise.
    rw [randomWalkProcess_apply, randomWalkProcess_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm
  have h_increment_eq :
      ∀ i,
        (fun ω ↦ randomWalkProcess Ym (t (i + 1)) ω - randomWalkProcess Ym (t i) ω) =ᵐ[P]
          (fun ω ↦ randomWalkProcess Y (t (i + 1)) ω - randomWalkProcess Y (t i) ω) := by
    intro i
    filter_upwards [h_partial_eq (t (i + 1)), h_partial_eq (t i)] with ω hω1 hω0
    simp [hω1, hω0]
  -- Proof comment: the original walk has the same increments almost everywhere as the measurable
  -- modified walk, so the independence transfers back.
  exact hYm_increment_indep.congr h_increment_eq

/-- The integer partial-sum walk of an i.i.d. sequence has stationary independent increments.
Disjoint time intervals use disjoint blocks of steps, and each increment law depends only on
the block length. -/
theorem randomWalkProcess_hasStationaryIndependentIncrements
    (μ : Measure Ω) (ξ : ℕ → Ω → ℤ) (hξ_iid : IsIID ξ μ) :
    HasStationaryIndependentIncrements (randomWalkProcess ξ) μ := by
  refine ⟨randomWalkProcess_hasIndepIncrements μ ξ hξ_iid.iIndepFun
    (fun n ↦ (hξ_iid.identDistrib n n).aemeasurable_fst), ?_⟩
  intro r s t
  have hleft :
      (fun ω ↦ randomWalkProcess ξ ((s + t) + r) ω - randomWalkProcess ξ (t + r) ω) =
        fun ω ↦ Finset.sum (Finset.range s) fun i ↦ ξ ((t + r) + i) ω := by
    funext ω
    simpa [add_assoc, add_left_comm, add_comm] using randomWalkProcess_blockIncrement ξ (t + r) s ω
  have hright :
      (fun ω ↦ randomWalkProcess ξ (s + r) ω - randomWalkProcess ξ r ω) =
        fun ω ↦ Finset.sum (Finset.range s) fun i ↦ ξ (r + i) ω := by
    funext ω
    simpa [add_assoc, add_left_comm, add_comm] using randomWalkProcess_blockIncrement ξ r s ω
  have hsum :=
    identDistrib_blockSum_of_iIndepFun_identDistrib
      μ ξ hξ_iid.iIndepFun hξ_iid.identDistrib (t + r) r s
  -- Proof comment: both increment laws reduce to translated block sums of the i.i.d. steps.
  simpa [hleft, hright] using hsum

end ProbabilityTheory
