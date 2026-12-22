/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Ring

/-!
# Allele frequencies in a finite population

A state records how many individuals carry a fixed allele. Normalizing this
count gives the same observable for the Moran and Wright–Fisher chains.
The bounds, injectivity and single-step changes below depend only on the
population size. The transition laws belong to the individual models.
-/

public section

noncomputable section

namespace ProbabilityTheory

variable (N : ℕ+)

/-- The type-`A` gene frequency corresponding to the count state `i ∈ {0, ..., N}`. -/
@[expose] def alleleFrequency (i : Fin (N + 1)) : ℝ :=
  (i : ℝ) / N

/-- The allele frequency at state `0` is `0`. -/
theorem alleleFrequency_zero :
    alleleFrequency N 0 = 0 := by
  -- The zero count state has zero frequency by definition.
  simp [alleleFrequency]

/-- The allele frequency at the maximal state is `1`. -/
theorem alleleFrequency_last :
    alleleFrequency N (Fin.last N) = 1 := by
  -- The maximal count state has count `N`, so dividing by `N` gives frequency `1`.
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast N.ne_zero
  simp [alleleFrequency, hN]

/-- Every allele frequency is nonnegative. -/
theorem alleleFrequency_nonneg (i : Fin (N + 1)) :
    0 ≤ alleleFrequency N i := by
  -- The count `i` and the population size `N` are both nonnegative.
  have hN : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  exact div_nonneg (by positivity) hN.le

/-- Every allele frequency is at most `1`. -/
theorem alleleFrequency_le_one (i : Fin (N + 1)) :
    alleleFrequency N i ≤ 1 := by
  -- The count coordinate satisfies `i ≤ N`, and division by the positive size `N` preserves
  -- that bound.
  have hN : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  have hi : (i : ℝ) ≤ N := by
    exact_mod_cast (Nat.lt_succ_iff.mp i.2)
  have hdiv : (i : ℝ) / N ≤ N / N := by
    exact div_le_div_of_nonneg_right hi hN.le
  simpa [alleleFrequency, hN.ne'] using hdiv

/-- The allele frequency has bounded range on the finite state space. -/
theorem alleleFrequency_isBounded :
    Bornology.IsBounded (Set.range (alleleFrequency N)) := by
  exact (Set.toFinite _).isBounded

/-- Moving to the successor state raises the allele frequency by `1 / N`.
-/
theorem alleleFrequency_succ (i : Fin (N + 1)) (h : (i : ℕ) + 1 < N + 1) :
    alleleFrequency N ⟨(i : ℕ) + 1, h⟩ = alleleFrequency N i + 1 / N := by
  -- Rewrite both sides to the same rational expression in the count coordinate.
  calc
    alleleFrequency N ⟨(i : ℕ) + 1, h⟩ = ((((i : ℕ) + 1 : ℕ) : ℝ) / N) := by
      rw [alleleFrequency]
    _ = (((i : ℝ) + 1) / N) := by
      rw [Nat.cast_add, Nat.cast_one]
    _ = alleleFrequency N i + 1 / N := by
      rw [alleleFrequency]
      ring

/-- Moving to the predecessor state lowers the allele frequency by
`1 / N`. -/
theorem alleleFrequency_pred (i : Fin (N + 1)) (h : (i : ℕ) ≠ 0) :
    alleleFrequency N ⟨(i : ℕ) - 1, by omega⟩ = alleleFrequency N i - 1 / N := by
  have hi : 1 ≤ (i : ℕ) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
  -- Rewrite both sides to the same linear expression in the count coordinate.
  calc
    alleleFrequency N ⟨(i : ℕ) - 1, by omega⟩ = ((((i : ℕ) - 1 : ℕ) : ℝ) / N) := by
      rw [alleleFrequency]
    _ = (((i : ℝ) - 1) / N) := by
      rw [Nat.cast_sub hi, Nat.cast_one]
    _ = alleleFrequency N i - 1 / N := by
      rw [alleleFrequency]
      ring

/-- The allele frequency map is injective because all states are scaled
by the same positive population size `N`. -/
theorem alleleFrequency_injective :
    Function.Injective (alleleFrequency N) := by
  intro i j hij
  apply Fin.ext
  have hmul := congrArg (fun t : ℝ ↦ t * (N : ℝ)) hij
  have hcast : (i : ℝ) = (j : ℝ) := by
    -- Proof comment: multiplying by the common nonzero denominator `N` recovers the underlying
    -- count coordinates.
    simpa [alleleFrequency, N.ne_zero] using hmul
  exact_mod_cast hcast

end ProbabilityTheory
