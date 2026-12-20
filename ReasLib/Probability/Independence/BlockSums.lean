/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Probability.IdentDistrib
public import ReasLib.Probability.Independence.Blocks

import Mathlib.Probability.IdentDistribIndep

/-!
# Independence and laws of block sums

The sums of an independent sequence of integer-valued random variables over
adjacent half-open blocks are independent when the block endpoints are
nondecreasing. If the variables are also identically distributed, the law of
a block sum depends only on its length. These facts give independent and
stationary increments for partial sums of an i.i.d. sequence.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For an independent sequence of measurable integer-valued random variables, the sums over the
adjacent half-open intervals of a nondecreasing sequence of endpoints are independent. -/
theorem iIndepFun_blockSums_of_iIndepFun
    (μ : Measure Ω) (ζ : ℕ → Ω → ℤ) (hζ_indep : iIndepFun ζ μ)
    (hζ_meas : ∀ n, Measurable (ζ n)) (t : ℕ → ℕ) (ht : Monotone t) :
    iIndepFun (fun i ω ↦ Finset.sum (Finset.Ico (t i) (t (i + 1))) fun j ↦ ζ j ω) μ := by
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
      iIndepFun (fun i ω (j : I i) ↦ ζ j ω) μ :=
    iIndepFun_block_of_pairwise_disjoint_blocks μ ζ I h_disjoint hζ_indep hζ_meas
  let blockSum := fun i (f : (j : I i) → ℤ) ↦
    Finset.sum (Finset.attach (Finset.Ico (t i) (t (i + 1)))) fun j ↦ f j
  have h_blockSum_meas : ∀ i, Measurable (blockSum i) := by
    intro i
    -- Proof comment: the block sum is a finite sum of measurable coordinate evaluations.
    refine Finset.measurable_sum _ ?_
    intro j hj
    exact measurable_pi_apply j
  have h_blockSum_indep :
      iIndepFun (fun i ω ↦ blockSum i (fun j : I i ↦ ζ j ω)) μ :=
    h_blocks.comp blockSum h_blockSum_meas
  -- Proof comment: identify the attached-subtype block sum with the usual `Ico`-indexed sum.
  refine h_blockSum_indep.congr ?_
  intro i
  exact Filter.Eventually.of_forall fun ω ↦
    Finset.sum_attach (Finset.Ico (t i) (t (i + 1))) (fun j ↦ ζ j ω)

/-- The sums of two blocks of the same length in an i.i.d. integer-valued sequence have the same
law, regardless of their starting indices. -/
theorem identDistrib_blockSum_of_iIndepFun_identDistrib
    (μ : Measure Ω) (ζ : ℕ → Ω → ℤ) (hζ_indep : iIndepFun ζ μ)
    (hζ_ident : ∀ m n : ℕ, IdentDistrib (ζ m) (ζ n) μ μ) (a b n : ℕ) :
    IdentDistrib
      (fun ω ↦ Finset.sum (Finset.range n) fun i ↦ ζ (a + i) ω)
      (fun ω ↦ Finset.sum (Finset.range n) fun i ↦ ζ (b + i) ω)
      μ μ := by
  -- Proof comment: compare the translated blocks as `Fin n`-indexed random vectors whose
  -- coordinates are i.i.d., then postcompose with the measurable finite-sum map.
  have hvec :
      IdentDistrib
        (fun ω ↦ fun i : Fin n ↦ ζ (a + i) ω)
        (fun ω ↦ fun i : Fin n ↦ ζ (b + i) ω)
        μ μ := by
    let ga : Fin n → ℕ := fun i ↦ a + i
    let gb : Fin n → ℕ := fun i ↦ b + i
    refine IdentDistrib.pi ?_ ?_ ?_
    · intro i
      exact hζ_ident (a + i) (b + i)
    · exact hζ_indep.precomp (g := ga) (fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij))
    · exact hζ_indep.precomp (g := gb) (fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij))
  let blockSum : (Fin n → ℤ) → ℤ := fun v ↦ ∑ i : Fin n, v i
  have h_blockSum_meas : Measurable blockSum := by
    -- Proof comment: finite sums of measurable coordinate projections are measurable.
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact measurable_pi_apply i
  have hsum :
      IdentDistrib
        (blockSum ∘ fun ω ↦ fun i : Fin n ↦ ζ (a + i) ω)
        (blockSum ∘ fun ω ↦ fun i : Fin n ↦ ζ (b + i) ω)
        μ μ := by
    simpa [blockSum, Function.comp] using hvec.comp h_blockSum_meas
  have hleft :
      (blockSum ∘ fun ω ↦ fun i : Fin n ↦ ζ (a + i) ω) =
        fun ω ↦ Finset.sum (Finset.range n) fun i ↦ ζ (a + i) ω := by
    funext ω
    simpa [blockSum, Function.comp] using
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ζ (a + i) ω) n)
  have hright :
      (blockSum ∘ fun ω ↦ fun i : Fin n ↦ ζ (b + i) ω) =
        fun ω ↦ Finset.sum (Finset.range n) fun i ↦ ζ (b + i) ω := by
    funext ω
    simpa [blockSum, Function.comp] using
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ζ (b + i) ω) n)
  -- Proof comment: rewrite the `Fin n` total sums back to `Finset.range n`.
  simpa [hleft, hright] using hsum

end ProbabilityTheory
