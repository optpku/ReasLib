/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Empirical counts for paired samples

A rational point of the finite probability simplex can be scaled by a
positive integer so that all coordinates are natural-number counts. For
paired samples of observed and hidden values, summing the joint counts over
the hidden value gives the observed count. This also identifies the sum with
the scaled simplex coordinate when the observed counts have that form.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

namespace ProbabilityTheory

open scoped BigOperators

/-- Rational coordinates of a simplex point lift to nonnegative rational coordinates
with the same real values. -/
private lemma exists_nonneg_rat_coordinates
    {m : ℕ} (g : Fin m → ℝ) (hg : g ∈ standardSimplex ℝ (Fin m))
    (hRat : ∀ i, ∃ q : ℚ, g i = q) :
    ∃ q : Fin m → ℚ≥0, ∀ i, (q i : ℝ) = g i := by
  -- Extract rational representatives and use simplex nonnegativity to promote them to `ℚ≥0`.
  choose qRat hqRat using hRat
  let q : Fin m → ℚ≥0 := fun i ↦
    ⟨qRat i, by
      have hgi : 0 ≤ g i := (mem_Icc_of_mem_standardSimplex hg i).1
      have hqi : 0 ≤ (qRat i : ℝ) := by
        simpa [hqRat i] using hgi
      exact Rat.cast_nonneg.mp hqi⟩
  refine ⟨q, ?_⟩
  intro i
  -- The lift does not change the corresponding real coordinate.
  simpa [q] using (hqRat i).symm

/-- Finitely many nonnegative rational coordinates admit a common positive denominator
whose scaled coordinates are natural numbers. -/
private lemma exists_nat_counts_of_nnrat
    {m : ℕ} (q : Fin m → ℚ≥0) :
    ∃ r : ℕ, 0 < r ∧ ∃ N : Fin m → ℕ, ∀ i, (N i : ℝ) = (r : ℝ) * (q i : ℝ) := by
  let r : ℕ := ∏ i, (q i).den
  let N : Fin m → ℕ := fun i ↦ (q i).num * ∏ j ∈ Finset.univ.erase i, (q j).den
  refine ⟨r, ?_, N, ?_⟩
  · -- Every denominator is positive, so the full product is positive.
    dsimp [r]
    exact Finset.prod_pos fun i _ ↦ NNRat.den_pos (q i)
  · intro i
    -- Split off the `i`-th denominator from the common product and use `q * q.den = q.num`.
    have hsplit :
        (∏ j ∈ Finset.univ.erase i, (q j).den) * (q i).den = r := by
      simpa [r] using
        (Finset.prod_erase_mul
          (Finset.univ)
          (fun j : Fin m ↦ (q j).den)
          (by simp : i ∈ Finset.univ))
    have hmul : ((q i).num : ℝ) = (q i : ℝ) * (q i).den := by
      exact_mod_cast (NNRat.mul_den_eq_num (q i)).symm
    calc
      (N i : ℝ) = ((q i).num : ℝ) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ) := by
        simp [N, Nat.cast_mul, Nat.cast_prod]
      _ = ((q i : ℝ) * (q i).den) * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ) := by
        rw [hmul]
      _ = (q i : ℝ) * ((∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ)) * (q i).den) := by
        ring
      _ = (q i : ℝ) * (r : ℝ) := by
        have hsplitReal :
            (∏ j ∈ Finset.univ.erase i, ((q j).den : ℝ)) * (q i).den = (r : ℝ) := by
          exact_mod_cast hsplit
        rw [hsplitReal]
      _ = (r : ℝ) * (q i : ℝ) := by ring

/-- The hidden-state fibers over a fixed observed value partition that observed fiber,
so their cardinalities sum to its cardinality. -/
private lemma sum_pair_fiber_cards_eq_observed_card
    {m n r : ℕ} (x : Fin r → Fin n) (y : Fin r → Fin m) (i : Fin m) :
    ∑ j, (Finset.univ.filter fun k : Fin r ↦ y k = i ∧ x k = j).card =
      (Finset.univ.filter fun k : Fin r ↦ y k = i).card := by
  -- Count the fixed observed fiber by summing the cardinalities of its hidden-state fibers.
  symm
  simpa [Finset.filter_filter, and_assoc, and_left_comm, and_comm] using
    (Finset.card_eq_sum_card_fiberwise
      (f := x)
      (s := Finset.univ.filter fun k : Fin r ↦ y k = i)
      (t := (Finset.univ : Finset (Fin n)))
      (fun k hk ↦ by simp))

/-- If a simplex vector `g` has rational coordinates, then there is a positive sample
size `r` for which every expected count `r * g i` is a natural number. -/
theorem exists_nat_counts_of_mem_stdSimplex
    {m : ℕ} (g : Fin m → ℝ) (hg : g ∈ standardSimplex ℝ (Fin m))
    (hRat : ∀ i, ∃ q : ℚ, g i = q) :
    ∃ r : ℕ, 0 < r ∧ ∃ N : Fin m → ℕ, ∀ i, (N i : ℝ) = (r : ℝ) * g i := by
  -- Lift the rational coordinates to `ℚ≥0` and then clear their common denominator.
  obtain ⟨q, hq⟩ := exists_nonneg_rat_coordinates g hg hRat
  obtain ⟨r, hrPos, N, hN⟩ := exists_nat_counts_of_nnrat q
  refine ⟨r, hrPos, N, ?_⟩
  intro i
  -- Transport the common-denominator identity back from the lifted coordinates to `g`.
  calc
    (N i : ℝ) = (r : ℝ) * (q i : ℝ) := hN i
    _ = (r : ℝ) * g i := by rw [hq i]

/-- For paired finite samples `x` and `y`, summing the joint counts `Nxy i j` over the
hidden value `j` gives the observed count `N i`. -/
theorem sum_pair_counts_eq_observed_count
    {m n r : ℕ} (x : Fin r → Fin n) (y : Fin r → Fin m)
    (N : Fin m → ℕ) (Nxy : Fin m → Fin n → ℕ)
    (hy : ∀ i, (Finset.univ.filter fun k : Fin r ↦ y k = i).card = N i)
    (hxy : ∀ i j, (Finset.univ.filter fun k : Fin r ↦ y k = i ∧ x k = j).card = Nxy i j) :
    ∀ i, ∑ j, Nxy i j = N i := by
  intro i
  -- Sum the pair counts over the hidden value and rewrite them back to observed counts.
  calc
    ∑ j, Nxy i j =
        ∑ j, (Finset.univ.filter fun k : Fin r ↦ y k = i ∧ x k = j).card := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [← hxy i j]
    _ = (Finset.univ.filter fun k : Fin r ↦ y k = i).card :=
      sum_pair_fiber_cards_eq_observed_card x y i
    _ = N i := hy i

/-- If the observed counts of paired samples `x` and `y` satisfy `N i = r * g i` in the reals,
then the sum of joint counts over the hidden coordinate, cast to the reals, equals `r * g i`. -/
theorem sum_pair_counts_eq_scaled_observed_count
    {m n r : ℕ} (g : Fin m → ℝ) (x : Fin r → Fin n) (y : Fin r → Fin m)
    (N : Fin m → ℕ) (Nxy : Fin m → Fin n → ℕ) (hN : ∀ i, (N i : ℝ) = (r : ℝ) * g i)
    (hy : ∀ i, (Finset.univ.filter fun k : Fin r ↦ y k = i).card = N i)
    (hxy : ∀ i j, (Finset.univ.filter fun k : Fin r ↦ y k = i ∧ x k = j).card = Nxy i j) :
    ∀ i, ((∑ j, Nxy i j : ℕ) : ℝ) = (r : ℝ) * g i := by
  intro i
  exact Eq.trans
    (congrArg (fun t : ℕ ↦ (t : ℝ)) (sum_pair_counts_eq_observed_count x y N Nxy hy hxy i))
    (hN i)

end ProbabilityTheory
