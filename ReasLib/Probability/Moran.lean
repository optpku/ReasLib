/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Markov.FiniteState
public import ReasLib.Probability.Martingale.SquareVariation
public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.TransitionMatrix.Moments
public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete Moran model

At frequency `x = i / N`, the type count moves up or down by one with
probability `x * (1 - x)` in each direction. The frequency process is a
martingale whose predictable quadratic variation accumulates the conditional
one-step variances `2 * x * (1 - x) / N²`. Among stochastic matrices with
nearest-neighbor support, zero drift and this variance formula characterize
the Moran transition matrix.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable (N : ℕ+)

/-- The type-`A` gene frequency corresponding to the Moran count state `i ∈ {0, ..., N}`. -/
@[expose] def moranFrequency (i : Fin (N + 1)) : ℝ :=
  (i : ℝ) / N

/-- The one-step move probability `x (1 - x)` of the Moran model, written in terms of the
current frequency `x = i / N`. -/
@[expose] def moranMoveProb : Fin (N + 1) → ℝ≥0∞ :=
  fun i ↦ ENNReal.ofReal <| moranFrequency N i * (1 - moranFrequency N i)

/-- The probability of staying at the same count in the discrete Moran model. -/
@[expose] def moranStayProb : Fin (N + 1) → ℝ≥0∞ :=
  fun i ↦ ENNReal.ofReal <| (moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ)

/-- The discrete Moran model has state space
`Fin (N + 1)`, representing the frequencies `{0, 1 / N, ..., 1}`, and one-step transition matrix
given by moving from `i` to `i ± 1` with probability `x (1 - x)` and staying put with
probability `x^2 + (1 - x)^2`, where `x = i / N`. -/
@[expose] def moranTransitionMatrix : Fin (N + 1) → Fin (N + 1) → ℝ≥0∞
  | i, j =>
      if (j : ℕ) = (i : ℕ) + 1 then moranMoveProb N i
      else if j = i then moranStayProb N i
      else if (i : ℕ) = (j : ℕ) + 1 then moranMoveProb N i
      else 0

/-- The Moran frequency at state `0` is `0`. -/
theorem moranFrequency_zero :
    moranFrequency N 0 = 0 := by
  -- The zero count state has zero frequency by definition.
  simp [moranFrequency]

/-- The Moran frequency at the maximal state is `1`. -/
theorem moranFrequency_last :
    moranFrequency N (Fin.last N) = 1 := by
  -- The maximal count state has count `N`, so dividing by `N` gives frequency `1`.
  have hN : (N : ℝ) ≠ 0 := by
    exact_mod_cast N.ne_zero
  simp [moranFrequency, hN]

/-- Every Moran frequency is nonnegative. -/
theorem moranFrequency_nonneg (i : Fin (N + 1)) :
    0 ≤ moranFrequency N i := by
  -- The count `i` and the population size `N` are both nonnegative.
  have hN : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  exact div_nonneg (by positivity) hN.le

/-- Every Moran frequency is at most `1`. -/
theorem moranFrequency_le_one (i : Fin (N + 1)) :
    moranFrequency N i ≤ 1 := by
  -- The count coordinate satisfies `i ≤ N`, and division by the positive size `N` preserves
  -- That bound.
  have hN : (0 : ℝ) < N := by
    exact_mod_cast N.pos
  have hi : (i : ℝ) ≤ N := by
    exact_mod_cast (Nat.lt_succ_iff.mp i.2)
  have hdiv : (i : ℝ) / N ≤ N / N := by
    exact div_le_div_of_nonneg_right hi hN.le
  simpa [moranFrequency, hN.ne'] using hdiv

/-- The Moran move probability vanishes at state `0`. -/
private theorem moranMoveProb_zero :
    moranMoveProb N 0 = 0 := by
  -- At frequency `0`, the factor `x` in `x (1 - x)` vanishes.
  simp [moranMoveProb, moranFrequency_zero]

/-- The Moran move probability vanishes at the maximal state. -/
private theorem moranMoveProb_last :
    moranMoveProb N (Fin.last N) = 0 := by
  -- At frequency `1`, the factor `(1 - x)` in `x (1 - x)` vanishes.
  simp [moranMoveProb, moranFrequency_last]

/-- Each Moran row entry splits into the mutually exclusive successor,
self, and predecessor contributions. -/
private theorem moranTransitionMatrix_apply_nat
    (i : Fin (N + 1)) {k : ℕ} (hk : k < N + 1) :
    moranTransitionMatrix N i ⟨k, hk⟩ =
      (if k = (i : ℕ) + 1 then moranMoveProb N i else 0) +
        (if k = (i : ℕ) then moranStayProb N i else 0) +
          (if (i : ℕ) = k + 1 then moranMoveProb N i else 0) := by
  -- Split into the three mutually exclusive one-step destinations.
  by_cases hsucc : k = (i : ℕ) + 1
  · have hstay : k ≠ (i : ℕ) := by omega
    have himpossible : (i : ℕ) ≠ (i : ℕ) + 1 + 1 := by omega
    simp [moranTransitionMatrix, hsucc, himpossible]
  · by_cases hstay : k = (i : ℕ)
    · have hpred : (i : ℕ) ≠ k + 1 := by omega
      simp [moranTransitionMatrix, hstay]
    · by_cases hpred : (i : ℕ) = k + 1
      · have himpossible : k ≠ k + 1 + 1 := by omega
        have hne : (⟨k, hk⟩ : Fin (N + 1)) ≠ i := by
          intro hki
          exact hstay (Fin.ext_iff.mp hki)
        simp [moranTransitionMatrix, hpred, himpossible, hne]
      · simp [moranTransitionMatrix, hsucc, hstay, hpred, Fin.ext_iff]

/-- The successor contribution in a Moran row always reduces to the move
probability itself, because the missing boundary case has move mass `0`. -/
private theorem moranSuccessorMass (i : Fin (N + 1)) :
    (if _h : (i : ℕ) + 1 < N + 1 then moranMoveProb N i else 0) = moranMoveProb N i := by
  by_cases h : (i : ℕ) + 1 < N + 1
  · -- In the interior, the successor index exists and the `if` is literal.
    simp [h]
  · -- At the top boundary, `i` must be the maximal state and the move mass is zero.
    have hiVal : (i : ℕ) = N := by
      omega
    have hi : i = Fin.last N := by
      exact Fin.ext hiVal
    simp [hi, moranMoveProb_last]

/-- Taking `toReal` removes the `ENNReal.ofReal` wrapper on the Moran
move probability. -/
theorem moranMoveProb_toReal (i : Fin (N + 1)) :
    (moranMoveProb N i).toReal =
      moranFrequency N i * (1 - moranFrequency N i) := by
  have hnonneg : 0 ≤ moranFrequency N i * (1 - moranFrequency N i) := by
    exact mul_nonneg (moranFrequency_nonneg (N := N) i)
      (sub_nonneg.mpr (moranFrequency_le_one (N := N) i))
  -- The Moran move probability is an `ENNReal.ofReal` of a nonnegative quantity.
  simp [moranMoveProb, ENNReal.toReal_ofReal, hnonneg]

/-- Taking `toReal` removes the `ENNReal.ofReal` wrapper on the Moran
stay probability. -/
theorem moranStayProb_toReal (i : Fin (N + 1)) :
    (moranStayProb N i).toReal =
      (moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ) := by
  have hnonneg :
      0 ≤ (moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ) := by
    positivity
  -- The stay mass is also an `ENNReal.ofReal`, now of the textbook polynomial `x^2 + (1-x)^2`.
  simp [moranStayProb, ENNReal.toReal_ofReal, hnonneg]

/-- Moving to the successor state raises the Moran frequency by `1 / N`.
-/
theorem moranFrequency_succ (i : Fin (N + 1)) (h : (i : ℕ) + 1 < N + 1) :
    moranFrequency N ⟨(i : ℕ) + 1, h⟩ = moranFrequency N i + 1 / N := by
  -- Rewrite both sides to the same rational expression in the count coordinate.
  calc
    moranFrequency N ⟨(i : ℕ) + 1, h⟩ = ((((i : ℕ) + 1 : ℕ) : ℝ) / N) := by
      rw [moranFrequency]
    _ = (((i : ℝ) + 1) / N) := by
      rw [Nat.cast_add, Nat.cast_one]
    _ = moranFrequency N i + 1 / N := by
      rw [moranFrequency]
      ring

/-- Moving to the predecessor state lowers the Moran frequency by
`1 / N`. -/
theorem moranFrequency_pred (i : Fin (N + 1)) (h : (i : ℕ) ≠ 0) :
    moranFrequency N ⟨(i : ℕ) - 1, by omega⟩ = moranFrequency N i - 1 / N := by
  have hi : 1 ≤ (i : ℕ) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
  -- Rewrite both sides to the same linear expression in the count coordinate.
  calc
    moranFrequency N ⟨(i : ℕ) - 1, by omega⟩ = ((((i : ℕ) - 1 : ℕ) : ℝ) / N) := by
      rw [moranFrequency]
    _ = (((i : ℝ) - 1) / N) := by
      rw [Nat.cast_sub hi, Nat.cast_one]
    _ = moranFrequency N i - 1 / N := by
      rw [moranFrequency]
      ring

/-- The predecessor contribution in a Moran row always reduces to the
move probability itself, because the missing boundary case has move mass `0`. -/
private theorem moranPredecessorMass (i : Fin (N + 1)) :
    (if _h : (i : ℕ) = 0 then 0 else moranMoveProb N i) = moranMoveProb N i := by
  by_cases h : (i : ℕ) = 0
  · -- At the bottom boundary, the predecessor move probability vanishes.
    have hi : i = 0 := by
      apply Fin.ext
      simpa using h
    simp [hi, moranMoveProb_zero]
  · -- Away from the boundary, the predecessor mass is literally the move probability.
    simp [h]

/-- The three possible one-step masses from state `i` add up to `1`. -/
private theorem moranLocalMass_sum_one (i : Fin (N + 1)) :
    moranMoveProb N i + moranStayProb N i + moranMoveProb N i = 1 := by
  have hmove_nonneg : 0 ≤ moranFrequency N i * (1 - moranFrequency N i) := by
    exact mul_nonneg (moranFrequency_nonneg (N := N) i)
      (sub_nonneg.mpr (moranFrequency_le_one (N := N) i))
  have hstay_nonneg :
      0 ≤ (moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ) := by
    positivity
  have hsum_nonneg :
      0 ≤ moranFrequency N i * (1 - moranFrequency N i) +
        ((moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ)) := by
    exact add_nonneg hmove_nonneg hstay_nonneg
  have hpoly :
      moranFrequency N i * (1 - moranFrequency N i) +
        ((moranFrequency N i) ^ (2 : ℕ) + (1 - moranFrequency N i) ^ (2 : ℕ)) +
        moranFrequency N i * (1 - moranFrequency N i) = 1 := by
    ring
  -- Rewrite the three masses to a single `ENNReal.ofReal` and apply the polynomial identity.
  rw [moranMoveProb, moranStayProb]
  rw [← ENNReal.ofReal_add hmove_nonneg hstay_nonneg]
  rw [← ENNReal.ofReal_add hsum_nonneg hmove_nonneg]
  simpa using congrArg ENNReal.ofReal hpoly

/-- Summing the successor branch over `Finset.univ` picks out the
successor move mass when the successor state exists. -/
private theorem moranSuccessorMassUniv (i : Fin (N + 1)) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦ if (j : ℕ) = (i : ℕ) + 1 then moranMoveProb N i else 0) =
      (if _h : (i : ℕ) + 1 < N + 1 then moranMoveProb N i else 0) := by
  by_cases h : (i : ℕ) + 1 < N + 1
  · let jsucc : Fin (N + 1) := ⟨(i : ℕ) + 1, h⟩
    rw [Finset.sum_eq_single_of_mem jsucc (by simp)]
    · simp [jsucc, h]
    · intro j _ hj
      have hneq : (j : ℕ) ≠ (i : ℕ) + 1 := by
        intro hji
        exact hj (Fin.ext hji)
      simp [hneq]
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      have hneq : (j : ℕ) ≠ (i : ℕ) + 1 := by
        intro hji
        exact h (by simpa [hji] using j.2)
      simp [hneq]

/-- Summing the stay branch over `Finset.univ` picks out the stay
mass. -/
private theorem moranStayMassUniv (i : Fin (N + 1)) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦ if (j : ℕ) = (i : ℕ) then moranStayProb N i else 0) =
      moranStayProb N i := by
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · simp
  · intro j _ hj
    have hneq : (j : ℕ) ≠ (i : ℕ) := by
      intro hji
      exact hj (Fin.ext hji)
    simp [hneq]

/-- Summing the predecessor branch over `Finset.univ` picks out the
predecessor move mass when the predecessor state exists. -/
private theorem moranPredecessorMassUniv (i : Fin (N + 1)) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦ if (i : ℕ) = (j : ℕ) + 1 then moranMoveProb N i else 0) =
      (if _h : (i : ℕ) = 0 then 0 else moranMoveProb N i) := by
  by_cases h : (i : ℕ) = 0
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      have hneq : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hneq]
  · let jpred : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hjpred : (i : ℕ) = (jpred : ℕ) + 1 := by
      dsimp [jpred]
      omega
    rw [Finset.sum_eq_single_of_mem jpred (by simp [jpred])]
    · rw [ite_eq_left hjpred]
      simp [h]
    · intro j _ hj
      have hneq : (i : ℕ) ≠ (j : ℕ) + 1 := by
        intro hij
        exact hj (Fin.ext (by omega))
      simp [hneq]

/-- The discrete Moran transition matrix is stochastic. At count `i`, the two move masses
and the holding mass sum to one, with zero move mass at the endpoints. -/
theorem moranTransitionMatrix_isStochasticMatrix :
    IsStochasticMatrix (moranTransitionMatrix N) := by
  intro i
  -- Rewrite one row into the three successor/stay/predecessor branches and collapse them on
  -- `Finset.univ`.
  rw [tsum_fintype]
  calc
    ∑ j : Fin (N + 1), moranTransitionMatrix N i j
      = ∑ j : Fin (N + 1),
          ((if (j : ℕ) = (i : ℕ) + 1 then moranMoveProb N i else 0) +
            ((if (j : ℕ) = (i : ℕ) then moranStayProb N i else 0) +
              (if (i : ℕ) = (j : ℕ) + 1 then moranMoveProb N i else 0))) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simpa [add_assoc] using
            moranTransitionMatrix_apply_nat (N := N) i (k := (j : ℕ)) j.2
    _ = Finset.sum Finset.univ
          (fun j : Fin (N + 1) ↦
            if (j : ℕ) = (i : ℕ) + 1 then moranMoveProb N i else 0) +
        (Finset.sum Finset.univ
            (fun j : Fin (N + 1) ↦
              if (j : ℕ) = (i : ℕ) then moranStayProb N i else 0) +
          Finset.sum Finset.univ
            (fun j : Fin (N + 1) ↦
              if (i : ℕ) = (j : ℕ) + 1 then moranMoveProb N i else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = moranMoveProb N i + moranStayProb N i + moranMoveProb N i := by
          rw [moranSuccessorMassUniv, moranStayMassUniv, moranPredecessorMassUniv,
            moranSuccessorMass, moranPredecessorMass]
          ring
    _ = 1 := moranLocalMass_sum_one (N := N) i

/-- The range of the Moran frequency map is bounded. -/
private theorem moranFrequency_isBounded :
    Bornology.IsBounded (Set.range (moranFrequency N)) := by
  -- The Moran state space is finite, so the frequency image is automatically bounded.
  simpa using (Set.toFinite (Set.range (moranFrequency N))).isBounded

/-- The real mass of a Moran row entry is the corresponding real-valued
successor/self/predecessor branch. -/
private theorem moranTransitionMatrix_apply_nat_toReal
    (i : Fin (N + 1)) {k : ℕ} (hk : k < N + 1) :
    (moranTransitionMatrix N i ⟨k, hk⟩).toReal =
      (if k = (i : ℕ) + 1 then (moranMoveProb N i).toReal else 0) +
        (if k = (i : ℕ) then (moranStayProb N i).toReal else 0) +
          (if (i : ℕ) = k + 1 then (moranMoveProb N i).toReal else 0) := by
  -- The real-valued row formula has the same three cases as the ENNReal-valued row formula.
  by_cases hsucc : k = (i : ℕ) + 1
  · have hstay : k ≠ (i : ℕ) := by omega
    have himpossible : (i : ℕ) ≠ (i : ℕ) + 1 + 1 := by omega
    simp [moranTransitionMatrix, hsucc, himpossible]
  · by_cases hstay : k = (i : ℕ)
    · have hpred : (i : ℕ) ≠ k + 1 := by omega
      simp [moranTransitionMatrix, hstay]
    · by_cases hpred : (i : ℕ) = k + 1
      · have himpossible : k ≠ k + 1 + 1 := by omega
        have hne : (⟨k, hk⟩ : Fin (N + 1)) ≠ i := by
          intro hki
          exact hstay (Fin.ext_iff.mp hki)
        simp [moranTransitionMatrix, hpred, himpossible, hne]
      · have hne : (⟨k, hk⟩ : Fin (N + 1)) ≠ i := by
          intro hki
          exact hstay (Fin.ext_iff.mp hki)
        simp [moranTransitionMatrix, hsucc, hstay, hpred, hne]

/-- Summing a successor-indicator weighted term over the Moran state
space collapses to the unique successor index when it exists. -/
private theorem moranSuccessorWeightedSum
    (i : Fin (N + 1)) (g : Fin (N + 1) → ℝ) (c : ℝ) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦
          g j * (if (j : ℕ) = (i : ℕ) + 1 then c else 0)) =
      (if h : (i : ℕ) + 1 < N + 1 then g ⟨(i : ℕ) + 1, h⟩ * c else 0) := by
  by_cases h : (i : ℕ) + 1 < N + 1
  · let jsucc : Fin (N + 1) := ⟨(i : ℕ) + 1, h⟩
    -- Only the unique successor index contributes in the interior case.
    rw [Finset.sum_eq_single_of_mem jsucc (by simp)]
    · simp [jsucc, h]
    · intro j _ hj
      have hneq : (j : ℕ) ≠ (i : ℕ) + 1 := by
        intro hji
        exact hj (Fin.ext hji)
      simp [hneq]
  · -- At the top boundary there is no successor state, so every summand vanishes.
    rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      have hneq : (j : ℕ) ≠ (i : ℕ) + 1 := by
        intro hji
        exact h (by simpa [hji] using j.2)
      simp [hneq]

/-- Summing a stay-indicator weighted term over the Moran state space
collapses to the current state. -/
private theorem moranStayWeightedSum
    (i : Fin (N + 1)) (g : Fin (N + 1) → ℝ) (c : ℝ) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦ g j * (if (j : ℕ) = (i : ℕ) then c else 0)) =
      g i * c := by
  -- Only the current state survives the stay-indicator weight.
  rw [Finset.sum_eq_single_of_mem i (by simp)]
  · simp
  · intro j _ hj
    have hneq : (j : ℕ) ≠ (i : ℕ) := by
      intro hji
      exact hj (Fin.ext hji)
    simp [hneq]

/-- Summing a predecessor-indicator weighted term over the Moran state
space collapses to the unique predecessor index when it exists. -/
private theorem moranPredecessorWeightedSum
    (i : Fin (N + 1)) (g : Fin (N + 1) → ℝ) (c : ℝ) :
    Finset.sum Finset.univ
        (fun j : Fin (N + 1) ↦ g j * (if (i : ℕ) = (j : ℕ) + 1 then c else 0)) =
      (if h : (i : ℕ) = 0 then 0 else g ⟨(i : ℕ) - 1, by omega⟩ * c) := by
  by_cases h : (i : ℕ) = 0
  · -- At the lower boundary there is no predecessor index, so every summand vanishes.
    rw [Finset.sum_eq_zero]
    · simp [h]
    · intro j _
      have hneq : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp [hneq]
  · let jpred : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hjpred : (i : ℕ) = (jpred : ℕ) + 1 := by
      dsimp [jpred]
      omega
    -- Away from `0`, exactly the predecessor index contributes.
    rw [Finset.sum_eq_single_of_mem jpred (by simp [jpred])]
    · rw [ite_eq_left hjpred]
      simp [h, jpred]
    · intro j _ hj
      have hneq : (i : ℕ) ≠ (j : ℕ) + 1 := by
        intro hij
        apply hj
        exact Fin.ext (by omega)
      simp [hneq]

/-- The real weighted sum of a Moran transition row consists of the observable at the
current count weighted by the holding mass and the observable at each available neighboring
count weighted by the move mass. -/
theorem moranWeightedRowToReal
    (i : Fin (N + 1)) (g : Fin (N + 1) → ℝ) :
    Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
      g j * (moranTransitionMatrix N i j).toReal) =
      (if h : (i : ℕ) + 1 < N + 1 then
        g ⟨(i : ℕ) + 1, h⟩ * (moranMoveProb N i).toReal
      else 0) +
        (g i * (moranStayProb N i).toReal +
          (if _h : (i : ℕ) = 0 then
            0
          else
            g ⟨(i : ℕ) - 1, by omega⟩ * (moranMoveProb N i).toReal)) := by
  -- Rewrite the whole row to the stable three-point real interface once, then
  -- Collapse the three weighted supports separately.
  calc
    Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
      g j * (moranTransitionMatrix N i j).toReal)
      = Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
          g j *
            ((if (j : ℕ) = (i : ℕ) + 1 then (moranMoveProb N i).toReal else 0) +
              ((if (j : ℕ) = (i : ℕ) then (moranStayProb N i).toReal else 0) +
                (if (i : ℕ) = (j : ℕ) + 1 then (moranMoveProb N i).toReal else 0)))) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simpa [add_assoc] using congrArg (fun t : ℝ ↦ g j * t)
            (moranTransitionMatrix_apply_nat_toReal (N := N) i (k := (j : ℕ)) j.2)
    _ = Finset.sum Finset.univ
          (fun j : Fin (N + 1) ↦
            g j * (if (j : ℕ) = (i : ℕ) + 1 then (moranMoveProb N i).toReal else 0)) +
        (Finset.sum Finset.univ
          (fun j : Fin (N + 1) ↦
            g j * (if (j : ℕ) = (i : ℕ) then (moranStayProb N i).toReal else 0)) +
          Finset.sum Finset.univ
            (fun j : Fin (N + 1) ↦
              g j * (if (i : ℕ) = (j : ℕ) + 1 then (moranMoveProb N i).toReal else 0))) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = (if h : (i : ℕ) + 1 < N + 1 then
          g ⟨(i : ℕ) + 1, h⟩ * (moranMoveProb N i).toReal
        else 0) +
        (g i * (moranStayProb N i).toReal +
          (if _h : (i : ℕ) = 0 then
            0
          else
            g ⟨(i : ℕ) - 1, by omega⟩ * (moranMoveProb N i).toReal)) := by
          rw [moranSuccessorWeightedSum, moranStayWeightedSum, moranPredecessorWeightedSum]

/-- The real-valued Moran local masses still sum to `1`. -/
private theorem moranLocalMass_sum_one_toReal (i : Fin (N + 1)) :
    (moranMoveProb N i).toReal + (moranStayProb N i).toReal + (moranMoveProb N i).toReal = 1 := by
  -- Remove the `ENNReal.ofReal` wrappers and simplify the textbook polynomial identity.
  rw [moranMoveProb_toReal, moranStayProb_toReal]
  ring

/-- Averaging the Moran frequency over one row of the transition matrix
returns the current frequency. -/
theorem moranFrequencyMeanStep (i : Fin (N + 1)) :
    Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
      moranFrequency N j * (moranTransitionMatrix N i j).toReal) =
      moranFrequency N i := by
  by_cases hzero : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hzero
    have hsucc : (i : ℕ) + 1 < N + 1 := by
      simp [hzero]
    -- At the absorbing state `0`, both the move mass and the frequency vanish.
    simp [moranWeightedRowToReal, hi, moranFrequency_zero, moranMoveProb_zero,
      moranStayProb_toReal]
  · by_cases hsucc : (i : ℕ) + 1 < N + 1
    · -- In the interior, the successor and predecessor shifts cancel and only the local mass sum
      -- Remains.
      calc
        Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
          moranFrequency N j * (moranTransitionMatrix N i j).toReal)
          = (moranFrequency N i + 1 / N) * (moranMoveProb N i).toReal +
              (moranFrequency N i * (moranStayProb N i).toReal +
                (moranFrequency N i - 1 / N) * (moranMoveProb N i).toReal) := by
              simp [moranWeightedRowToReal, hzero, hsucc, moranFrequency_succ, moranFrequency_pred]
        _ = moranFrequency N i *
              ((moranMoveProb N i).toReal + (moranStayProb N i).toReal +
                (moranMoveProb N i).toReal) := by ring
        _ = moranFrequency N i * 1 := by
              rw [moranLocalMass_sum_one_toReal]
        _ = moranFrequency N i := by ring
    · have hiVal : (i : ℕ) = N := by omega
      have hi : i = Fin.last N := Fin.ext hiVal
      -- At the absorbing state `1`, the move mass vanishes and only the stay term remains.
      simp [moranWeightedRowToReal, hi, moranFrequency_last, moranMoveProb_last,
        moranStayProb_toReal]

/-- The one-step squared frequency increment has rowwise mean
`(2 / N^2) * x * (1 - x)`. -/
theorem moranSquaredIncrementMeanStep (i : Fin (N + 1)) :
    Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
      (moranFrequency N j - moranFrequency N i) ^ (2 : ℕ) *
        (moranTransitionMatrix N i j).toReal) =
      ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i) := by
  by_cases hzero : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hzero
    have hsucc : (i : ℕ) + 1 < N + 1 := by
      simp [hzero]
    -- At the bottom boundary, the chain does not move, so the squared increment is zero.
    simp [moranWeightedRowToReal, hi, moranFrequency_zero, moranMoveProb_zero,
      moranStayProb_toReal]
  · by_cases hsucc : (i : ℕ) + 1 < N + 1
    · -- In the interior, only the two neighboring states contribute, each with squared increment
      -- `(1 / N)^2`.
      calc
        Finset.sum Finset.univ (fun j : Fin (N + 1) ↦
          (moranFrequency N j - moranFrequency N i) ^ (2 : ℕ) *
            (moranTransitionMatrix N i j).toReal)
          = ((1 / N : ℝ) ^ (2 : ℕ)) * (moranMoveProb N i).toReal +
              (0 * (moranStayProb N i).toReal +
                ((1 / N : ℝ) ^ (2 : ℕ)) * (moranMoveProb N i).toReal) := by
              simp [moranWeightedRowToReal, hzero, hsucc, moranFrequency_succ, moranFrequency_pred]
        _ = ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i) := by
              rw [moranMoveProb_toReal]
              ring
    · have hiVal : (i : ℕ) = N := by omega
      have hi : i = Fin.last N := Fin.ext hiVal
      -- At the top boundary, the chain again stays put almost surely.
      simp [moranWeightedRowToReal, hi, moranFrequency_last, moranMoveProb_last,
        moranStayProb_toReal]

/-- The cumulative sum of the variance contributions (2 / N²) x (1 - x) along a Moran count
process, where x is the frequency at each time strictly before the evaluation time. -/
@[expose] def moranPredictableQuadraticVariation {Ω : Type u}
    (X : ℕ → Ω → Fin (N + 1)) : ℕ → Ω → ℝ :=
  fun n ω ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) *
    Finset.sum (Finset.range n) (fun i ↦
      moranFrequency N (X i ω) * (1 - moranFrequency N (X i ω)))

/-- The Moran compensator at the next time equals its current value plus the variance
contribution of the current frequency. -/
theorem moranPredictableQuadraticVariation_succ {Ω : Type u}
    (X : ℕ → Ω → Fin (N + 1)) (n : ℕ) :
    moranPredictableQuadraticVariation N X (n + 1) =
      moranPredictableQuadraticVariation N X n +
        fun ω ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) *
          moranFrequency N (X n ω) * (1 - moranFrequency N (X n ω)) := by
  -- Split the finite sum at the last index and factor out the constant prefactor.
  ext ω
  simp [moranPredictableQuadraticVariation, Finset.sum_range_succ]
  ring

section

variable {N}

/-- The `toReal` row sum of the Moran transition matrix is `1`. -/
private theorem moranTransitionMatrix_rowSum_toReal
    (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1), (moranTransitionMatrix N i j).toReal = 1 := by
  have hp := moranTransitionMatrix_isStochasticMatrix N
  have hrow : ∑ j : Fin (N + 1), moranTransitionMatrix N i j = 1 := by
    simpa only [tsum_fintype] using hp i
  rw [← ENNReal.toReal_sum (fun j _ ↦ hp.entry_ne_top i j), hrow, ENNReal.toReal_one]

/-- The next-step conditional second moment of the Moran frequency is
the current square plus the explicit compensator density. -/
theorem moranFrequencySquareMeanStep
    (i : Fin (N + 1)) :
    ∑ j : Fin (N + 1),
        (moranFrequency N j) ^ (2 : ℕ) * (moranTransitionMatrix N i j).toReal =
      moranFrequency N i ^ (2 : ℕ) +
        ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i) := by
  have hCenteredMean :
      ∑ j : Fin (N + 1),
          (moranFrequency N j - moranFrequency N i) *
            (moranTransitionMatrix N i j).toReal = 0 := by
    -- Center the first moment around the current state and use the row-mean and row-sum formulas.
    calc
      ∑ j : Fin (N + 1),
          (moranFrequency N j - moranFrequency N i) *
            (moranTransitionMatrix N i j).toReal
        = ∑ j : Fin (N + 1),
            (moranFrequency N j * (moranTransitionMatrix N i j).toReal -
              moranFrequency N i * (moranTransitionMatrix N i j).toReal) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
      _ = ∑ j : Fin (N + 1),
            moranFrequency N j * (moranTransitionMatrix N i j).toReal -
          ∑ j : Fin (N + 1),
            moranFrequency N i * (moranTransitionMatrix N i j).toReal := by
              rw [Finset.sum_sub_distrib]
      _ = moranFrequency N i - moranFrequency N i *
            (∑ j : Fin (N + 1), (moranTransitionMatrix N i j).toReal) := by
              rw [moranFrequencyMeanStep, ← Finset.mul_sum]
      _ = moranFrequency N i - moranFrequency N i * 1 := by
              rw [moranTransitionMatrix_rowSum_toReal]
      _ = 0 := by ring
  have hLinearTerm :
      ∑ j : Fin (N + 1),
          (2 * moranFrequency N i * (moranFrequency N j - moranFrequency N i)) *
            (moranTransitionMatrix N i j).toReal = 0 := by
    -- The linear centered term vanishes because the centered first moment is zero.
    calc
      ∑ j : Fin (N + 1),
          (2 * moranFrequency N i * (moranFrequency N j - moranFrequency N i)) *
            (moranTransitionMatrix N i j).toReal
        = ∑ j : Fin (N + 1),
            (2 * moranFrequency N i) *
              ((moranFrequency N j - moranFrequency N i) *
                (moranTransitionMatrix N i j).toReal) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              ring
      _ = (2 * moranFrequency N i) *
            ∑ j : Fin (N + 1),
              (moranFrequency N j - moranFrequency N i) *
                (moranTransitionMatrix N i j).toReal := by
              rw [Finset.mul_sum]
      _ = 0 := by rw [hCenteredMean]; ring
  have hConstantTerm :
      ∑ j : Fin (N + 1),
          (moranFrequency N i ^ (2 : ℕ)) * (moranTransitionMatrix N i j).toReal =
        moranFrequency N i ^ (2 : ℕ) := by
    -- The constant contribution is the current square times the row mass `1`.
    calc
      ∑ j : Fin (N + 1),
          (moranFrequency N i ^ (2 : ℕ)) * (moranTransitionMatrix N i j).toReal
        = moranFrequency N i ^ (2 : ℕ) *
            ∑ j : Fin (N + 1), (moranTransitionMatrix N i j).toReal := by
              rw [← Finset.mul_sum]
      _ = moranFrequency N i ^ (2 : ℕ) * 1 := by
            rw [moranTransitionMatrix_rowSum_toReal]
      _ = moranFrequency N i ^ (2 : ℕ) := by ring
  -- Expand the square into centered quadratic, linear, and constant pieces.
  calc
    ∑ j : Fin (N + 1),
        (moranFrequency N j) ^ (2 : ℕ) * (moranTransitionMatrix N i j).toReal
      = ∑ j : Fin (N + 1),
          (((moranFrequency N j - moranFrequency N i) ^ (2 : ℕ)) +
              (2 * moranFrequency N i * (moranFrequency N j - moranFrequency N i)) +
              moranFrequency N i ^ (2 : ℕ)) *
            (moranTransitionMatrix N i j).toReal := by
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
    _ = ∑ j : Fin (N + 1),
          (moranFrequency N j - moranFrequency N i) ^ (2 : ℕ) *
            (moranTransitionMatrix N i j).toReal +
        (∑ j : Fin (N + 1),
            (2 * moranFrequency N i * (moranFrequency N j - moranFrequency N i)) *
              (moranTransitionMatrix N i j).toReal +
          ∑ j : Fin (N + 1),
            (moranFrequency N i ^ (2 : ℕ)) * (moranTransitionMatrix N i j).toReal) := by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            ring
    _ = ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i) +
        (0 + moranFrequency N i ^ (2 : ℕ)) := by
          rw [moranSquaredIncrementMeanStep, hLinearTerm, hConstantTerm]
    _ = moranFrequency N i ^ (2 : ℕ) +
        ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i) := by
          ring

end

section

variable {N}
variable {Ω : Type u} [MeasurableSpace Ω]
variable {P : Fin (N + 1) → ProbabilityMeasure Ω}
variable {X : ℕ → Ω → Fin (N + 1)}
variable [IsMarkovProcessRealization
  (fun n : ℕ ↦ discreteMatrixKernel (moranTransitionMatrix N) ^ n) P X]

/-- A realized chain is adapted to its own process filtration. -/
private theorem adapted_processFiltration_of_realization
    (hReal : IsMarkovProcessRealization
      (fun n : ℕ ↦ discreteMatrixKernel (moranTransitionMatrix N) ^ n) P X := inferInstance) :
    Adapted (processFiltration X) X := by
  intro n
  refine measurable_iff_comap_le.2 ?_
  rw [processFiltration_apply]
  exact le_inf (hReal.measurable_process n).comap_le (present_le_generatedFiltrationSpace X n)

/-- Bounded range makes every sampled observable `f (X n)` integrable
under the Moran realization law. -/
private theorem integrable_comp_process_of_boundedRange_realization
    {f : Fin (N + 1) → ℝ}
    (hf_bdd : Bornology.IsBounded (Set.range f)) (i : Fin (N + 1)) :
    ∀ n, Integrable (fun ω ↦ f (X n ω)) (P i : Measure Ω) := by
  intro n
  obtain ⟨R, hR⟩ := hf_bdd.exists_norm_le
  refine Integrable.mono' (integrable_const R)
    ((Measurable.of_discrete.comp
      (IsMarkovProcessRealization.measurable_process
        (κ := fun n : ℕ ↦ discreteMatrixKernel (moranTransitionMatrix N) ^ n)
        (P := P) (X := X) n)).aestronglyMeasurable) ?_
  filter_upwards with ω
  simpa using hR (f (X n ω)) ⟨X n ω, rfl⟩

/-- Every Moran frequency coordinate is square integrable under the
realization law, because the state space is finite and the frequency stays in `[0, 1]`. -/
private theorem moranFrequency_squareIntegrable
    (i : Fin (N + 1)) :
    ∀ n, Integrable (fun ω ↦ moranFrequency N (X n ω) ^ (2 : ℕ)) (P i : Measure Ω) := by
  let f : Fin (N + 1) → ℝ := fun x ↦ moranFrequency N x ^ (2 : ℕ)
  have hf_bdd : Bornology.IsBounded (Set.range f) := by
    -- The state space is finite, so every real-valued observable on it has bounded range.
    simpa [f] using (Set.toFinite (Set.range f)).isBounded
  -- Repackage the squared frequency coordinate as a bounded observable sampled along the chain.
  change ∀ n, Integrable (fun ω ↦ moranFrequency N (X n ω) ^ (2 : ℕ)) (P i : Measure Ω)
  simpa [f] using
    (integrable_comp_process_of_boundedRange_realization
      (N := N) (P := P) (X := X) hf_bdd i)

/-- Any realization of the discrete Moran chain makes the gene-frequency process a martingale. -/
theorem moranFrequency_martingale
    (i : Fin (N + 1)) :
    Martingale (fun k ω ↦ moranFrequency N (X k ω)) (processFiltration X) (P i : Measure Ω) := by
  let ℱ := processFiltration X
  let M : ℕ → Ω → ℝ := fun k ω ↦ moranFrequency N (X k ω)
  have hMsm : ∀ n, StronglyMeasurable (M n) := by
    let hReal :
        IsMarkovProcessRealization
          (fun n : ℕ ↦ discreteMatrixKernel (moranTransitionMatrix N) ^ n) P X := inferInstance
    have hmoran : Measurable (moranFrequency N) := Measurable.of_discrete
    intro n
    -- The frequency coordinate is a discrete measurable function of the Markov state.
    change StronglyMeasurable (fun ω ↦ moranFrequency N (X n ω))
    exact (hmoran.comp (hReal.measurable_process n)).stronglyMeasurable
  have hMad : StronglyAdapted ℱ M := by
    have hmoran : Measurable (moranFrequency N) := Measurable.of_discrete
    have hXad : Adapted (processFiltration X) X :=
      adapted_processFiltration_of_realization (N := N) (P := P) (X := X)
    have hMadapted : Adapted ℱ M := by
      intro n
      exact hmoran.comp (hXad n)
    exact hMadapted.stronglyAdapted
  have hMint : ∀ n, Integrable (M n) (P i : Measure Ω) := by
    -- The state space is finite, so the sampled frequency observable is integrable at every time.
    simpa using
      (integrable_comp_process_of_boundedRange_realization
        (N := N) (P := P) (X := X)
        (f := moranFrequency N) (moranFrequency_isBounded (N := N)) i)
  have hCondZero :
      ∀ n, (P i : Measure Ω)[fun ω ↦ M (n + 1) ω - M n ω | ℱ n] =ᵐ[(P i : Measure Ω)] 0 := by
    intro n
    -- Apply the one-step conditional expectation formula, then use the row mean.
    calc
      (P i : Measure Ω)[fun ω ↦ M (n + 1) ω - M n ω | ℱ n] =ᵐ[(P i : Measure Ω)]
          (P i : Measure Ω)[M (n + 1) | ℱ n] - (P i : Measure Ω)[M n | ℱ n] := by
            exact condExp_sub (hMint (n + 1)) (hMint n) (ℱ n)
      _ =ᵐ[(P i : Measure Ω)]
          (fun ω ↦ ∑ j : Fin (N + 1),
            moranFrequency N j * (moranTransitionMatrix N (X n ω) j).toReal) -
            (P i : Measure Ω)[M n | ℱ n] := by
              exact
                (condExp_next_eq_matrix_sum
                  (p := moranTransitionMatrix N) (P := P) (X := X)
                  inferInstance i n (moranFrequency N)).sub
                  Filter.EventuallyEq.rfl
      _ =ᵐ[(P i : Measure Ω)] M n - (P i : Measure Ω)[M n | ℱ n] := by
            refine (Filter.EventuallyEq.of_eq <| by
              funext ω
              exact moranFrequencyMeanStep (N := N) (i := X n ω)).sub Filter.EventuallyEq.rfl
      _ =ᵐ[(P i : Measure Ω)] M n - M n := by
            refine Filter.EventuallyEq.rfl.sub ?_
            exact Filter.EventuallyEq.of_eq
              (MeasureTheory.condExp_of_stronglyMeasurable
                ((processFiltration X).le n) (hMad n) (hMint n))
      _ =ᵐ[(P i : Measure Ω)] 0 := by
            simp
  -- The zero conditional expectation of each increment is the martingale constructor hypothesis.
  exact martingale_of_condExp_sub_eq_zero_nat hMad hMint hCondZero

/-- Given the current history, the conditional mean squared Moran frequency increment
equals the variance contribution of the current frequency. -/
private theorem moranSquaredIncrement_condExp
    (i : Fin (N + 1)) (n : ℕ) :
    (P i : Measure Ω)[fun ω ↦ (moranFrequency N (X (n + 1) ω) - moranFrequency N (X n ω)) ^ (2 : ℕ) |
        processFiltration X n] =ᵐ[(P i : Measure Ω)]
      fun ω ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N (X n ω) *
        (1 - moranFrequency N (X n ω)) := by
  let ℱ := processFiltration X
  let M : ℕ → Ω → ℝ := fun k ω ↦ moranFrequency N (X k ω)
  have hMmart : Martingale M ℱ (P i : Measure Ω) :=
    moranFrequency_martingale (N := N) (P := P) (X := X) i
  have hMsq : ∀ k, Integrable (fun ω ↦ M k ω ^ (2 : ℕ)) (P i : Measure Ω) :=
    moranFrequency_squareIntegrable (N := N) (P := P) (X := X) i
  have hMnSqMeas : StronglyMeasurable[ℱ n] (fun ω ↦ M n ω ^ (2 : ℕ)) := by
    -- The current square is already measurable with respect to the time-`n` history.
    simp only [pow_two]
    exact (hMmart.stronglyMeasurable n).mul (hMmart.stronglyMeasurable n)
  have hSquareCond :
      (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) | ℱ n] =ᵐ[(P i : Measure Ω)]
        fun ω ↦ M n ω ^ (2 : ℕ) +
          ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω) := by
    -- First identify the conditional expectation of the next square via the finite-state row
    -- average, then collapse that row average with `moranFrequencySquareMeanStep`.
    calc
      (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) | ℱ n] =ᵐ[(P i : Measure Ω)]
          fun ω ↦ ∑ j : Fin (N + 1),
            (moranFrequency N j) ^ (2 : ℕ) * (moranTransitionMatrix N (X n ω) j).toReal := by
              simpa using
                condExp_next_eq_matrix_sum
                  (p := moranTransitionMatrix N) (P := P) (X := X) inferInstance i n
                  (fun j ↦ moranFrequency N j ^ (2 : ℕ))
      _ =ᵐ[(P i : Measure Ω)]
          fun ω ↦ M n ω ^ (2 : ℕ) +
            ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω) := by
              exact Filter.EventuallyEq.of_eq <| by
                funext ω
                exact moranFrequencySquareMeanStep (N := N) (i := X n ω)
  -- Rewrite the squared increment into the square-moment difference and subtract the present
  -- square, which is already `ℱ n`-measurable.
  calc
    (P i : Measure Ω)[fun ω ↦ (M (n + 1) ω - M n ω) ^ (2 : ℕ) | ℱ n] =ᵐ[(P i : Measure Ω)]
        (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ) | ℱ n] := by
          exact (condExp_sqMomentDiff_eq_condExp_sqIncrement hMmart hMsq n).symm
    _ =ᵐ[(P i : Measure Ω)]
        (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) | ℱ n] -
          (P i : Measure Ω)[fun ω ↦ M n ω ^ (2 : ℕ) | ℱ n] := by
            exact condExp_sub (hMsq (n + 1)) (hMsq n) (ℱ n)
    _ =ᵐ[(P i : Measure Ω)]
        (fun ω ↦ M n ω ^ (2 : ℕ) +
          ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω)) -
          (P i : Measure Ω)[fun ω ↦ M n ω ^ (2 : ℕ) | ℱ n] := by
            exact hSquareCond.sub Filter.EventuallyEq.rfl
    _ =ᵐ[(P i : Measure Ω)]
        (fun ω ↦ M n ω ^ (2 : ℕ) +
          ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω)) -
          fun ω ↦ M n ω ^ (2 : ℕ) := by
            refine Filter.EventuallyEq.rfl.sub ?_
            exact Filter.EventuallyEq.of_eq
              (MeasureTheory.condExp_of_stronglyMeasurable
                ((processFiltration X).le n) hMnSqMeas (hMsq n))
    _ =ᵐ[(P i : Measure Ω)] fun ω ↦
        ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω) := by
          exact Filter.EventuallyEq.of_eq <| by
            funext ω
            change
              (moranFrequency N (X n ω) ^ (2 : ℕ) +
                  ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N (X n ω) *
                    (1 - moranFrequency N (X n ω)) -
                moranFrequency N (X n ω) ^ (2 : ℕ)) =
                ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N (X n ω) *
                  (1 - moranFrequency N (X n ω))
            ring

/-- For a realization of the discrete Moran chain, the explicit cumulative variance is a
square-variation process for the frequency martingale under each starting law. -/
theorem moranPredictableQuadraticVariation_isSquareVariationProcess
    (i : Fin (N + 1)) :
    IsSquareVariationProcess (processFiltration X) (P i : Measure Ω)
      (fun k ω ↦ moranFrequency N (X k ω)) (moranPredictableQuadraticVariation N X) :=
  by
    let ℱ := processFiltration X
    let M : ℕ → Ω → ℝ := fun k ω ↦ moranFrequency N (X k ω)
    let A : ℕ → Ω → ℝ := moranPredictableQuadraticVariation N X
    let density : ℕ → Ω → ℝ :=
      fun n ω ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n ω * (1 - M n ω)
    have hA_zero : A 0 = fun _ : Ω ↦ (0 : ℝ) := by
      funext ω
      simp [A, moranPredictableQuadraticVariation]
    have hMsm : ∀ n, StronglyMeasurable (M n) := by
      let hReal :
          IsMarkovProcessRealization
            (fun n : ℕ ↦ discreteMatrixKernel (moranTransitionMatrix N) ^ n) P X := inferInstance
      have hmoran : Measurable (moranFrequency N) := Measurable.of_discrete
      intro n
      -- The frequency process is a discrete measurable function of the chain state.
      change StronglyMeasurable (fun ω ↦ moranFrequency N (X n ω))
      exact (hmoran.comp (hReal.measurable_process n)).stronglyMeasurable
    have hMad : StronglyAdapted ℱ M := by
      have hmoran : Measurable (moranFrequency N) := Measurable.of_discrete
      have hXad : Adapted (processFiltration X) X :=
        adapted_processFiltration_of_realization (N := N) (P := P) (X := X)
      have hMadapted : Adapted ℱ M := by
        intro n
        exact hmoran.comp (hXad n)
      exact hMadapted.stronglyAdapted
    have hMmart : Martingale M ℱ (P i : Measure Ω) :=
      moranFrequency_martingale (N := N) (P := P) (X := X) i
    have hMsq : ∀ n, Integrable (fun ω ↦ M n ω ^ (2 : ℕ)) (P i : Measure Ω) :=
      moranFrequency_squareIntegrable (N := N) (P := P) (X := X) i
    have hDensityStrong : ∀ n, StronglyMeasurable[ℱ n] (density n) := by
      intro n
      -- The compensator density depends only on the current state `X n`.
      have hOneMinus : StronglyMeasurable[ℱ n] (fun ω ↦ 1 - M n ω) := by
        exact stronglyMeasurable_const.sub (hMad n)
      change StronglyMeasurable[ℱ n]
        (((fun _ : Ω ↦ (2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * M n) * (fun ω ↦ 1 - M n ω))
      exact (stronglyMeasurable_const.mul (hMad n)).mul hOneMinus
    have hATimeStrong : ∀ n, StronglyMeasurable[ℱ n] (A n) := by
      intro n
      induction n with
      | zero =>
          -- The compensator starts from the zero process.
          rw [hA_zero]
          simpa using
            (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ (0 : ℝ)))
      | succ n ih =>
          have hPrev : StronglyMeasurable[ℱ (n + 1)] (A n) := by
            exact ih.mono (Filtration.mono ℱ (Nat.le_succ n))
          have hTerm : StronglyMeasurable[ℱ (n + 1)] (density n) := by
            exact (hDensityStrong n).mono (Filtration.mono ℱ (Nat.le_succ n))
          have hStep : A (n + 1) = A n + density n := by
            simpa [density] using moranPredictableQuadraticVariation_succ (N := N) (X := X) n
          -- The recursion adds the current density to the previous compensator.
          simpa [hStep] using hPrev.add hTerm
    have hAPredictable : IsStronglyPredictable ℱ A := by
      refine IsStronglyPredictable.of_measurable_add_one (hATimeStrong 0) ?_
      intro n
      have hStep : A (n + 1) = A n + density n := by
        simpa [density] using moranPredictableQuadraticVariation_succ (N := N) (X := X) n
      rw [hStep]
      exact (hATimeStrong n).add (hDensityStrong n)
    have hAad : StronglyAdapted ℱ A := hATimeStrong
    let densityState : Fin (N + 1) → ℝ :=
      fun x ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N x * (1 - moranFrequency N x)
    have hDensityStateBdd : Bornology.IsBounded (Set.range densityState) := by
      -- Any real-valued function on the finite Moran state space has bounded range.
      simpa [densityState] using (Set.toFinite (Set.range densityState)).isBounded
    have hDensityInt : ∀ n, Integrable (density n) (P i : Measure Ω) := by
      intro n
      change Integrable (fun ω ↦ densityState (X n ω)) (P i : Measure Ω)
      simpa [densityState] using
        (integrable_comp_process_of_boundedRange_realization
          (N := N) (P := P) (X := X)
          (f := densityState) hDensityStateBdd i n)
    have hAint : ∀ n, Integrable (A n) (P i : Measure Ω) := by
      intro n
      induction n with
      | zero =>
          -- The initial compensator is the zero process.
          rw [hA_zero]
          simp
      | succ n ih =>
          have hStep : A (n + 1) = A n + density n := by
            simpa [density] using moranPredictableQuadraticVariation_succ (N := N) (X := X) n
          -- The recursion turns integrability of the compensator into integrability of the next
          -- Density increment.
          rw [hStep]
          exact ih.add (hDensityInt n)
    have hSquareAd : StronglyAdapted ℱ (fun n ω ↦ M n ω ^ (2 : ℕ)) := by
      intro n
      change StronglyMeasurable[ℱ n] (fun ω ↦ M n ω ^ (2 : ℕ))
      simp only [pow_two]
      exact (hMad n).mul (hMad n)
    have hMadiff : StronglyAdapted ℱ (fun n ω ↦ M n ω ^ (2 : ℕ) - A n ω) := by
      intro n
      exact (hSquareAd n).sub (hAad n)
    have hCondZero :
        ∀ n, (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - A (n + 1) ω -
            (M n ω ^ (2 : ℕ) - A n ω) | ℱ n] =ᵐ[(P i : Measure Ω)] 0 := by
      intro n
      have hAdiff : A (n + 1) - A n = density n := by
        have hStep : A (n + 1) = A n + density n := by
          simpa [density] using moranPredictableQuadraticVariation_succ (N := N) (X := X) n
        funext ω
        exact sub_eq_iff_eq_add'.2 (congrFun hStep ω)
      have hSqDiffInt :
          Integrable (fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ)) (P i : Measure Ω) :=
        (hMsq (n + 1)).sub (hMsq n)
      have hAdiffInt : Integrable (A (n + 1) - A n) (P i : Measure Ω) := by
        rw [hAdiff]
        exact hDensityInt n
      -- Rewrite the compensated-square increment into the square increment minus
      -- The explicit density, then use the already-proved conditional squared-increment formula.
      calc
        (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - A (n + 1) ω -
            (M n ω ^ (2 : ℕ) - A n ω) | ℱ n] =ᵐ[(P i : Measure Ω)]
            (P i : Measure Ω)[fun ω ↦
              (M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ)) - (A (n + 1) ω - A n ω) | ℱ n] := by
                refine condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
                ring
        _ =ᵐ[(P i : Measure Ω)]
            (P i : Measure Ω)[fun ω ↦ M (n + 1) ω ^ (2 : ℕ) - M n ω ^ (2 : ℕ) | ℱ n] -
              (P i : Measure Ω)[A (n + 1) - A n | ℱ n] := by
                exact condExp_sub hSqDiffInt hAdiffInt (ℱ n)
        _ =ᵐ[(P i : Measure Ω)]
            (P i : Measure Ω)[fun ω ↦ (M (n + 1) ω - M n ω) ^ (2 : ℕ) | ℱ n] -
              (P i : Measure Ω)[A (n + 1) - A n | ℱ n] := by
                exact (condExp_sqMomentDiff_eq_condExp_sqIncrement hMmart hMsq n).sub
                  Filter.EventuallyEq.rfl
        _ =ᵐ[(P i : Measure Ω)] density n - (P i : Measure Ω)[A (n + 1) - A n | ℱ n] := by
              exact (moranSquaredIncrement_condExp (N := N) (P := P) (X := X) i n).sub
                Filter.EventuallyEq.rfl
        _ =ᵐ[(P i : Measure Ω)] density n - density n := by
              rw [hAdiff]
              refine Filter.EventuallyEq.rfl.sub ?_
              exact Filter.EventuallyEq.of_eq
                (MeasureTheory.condExp_of_stronglyMeasurable
                  ((processFiltration X).le n) (hDensityStrong n) (hDensityInt n))
        _ =ᵐ[(P i : Measure Ω)] 0 := by
              simp [density]
    -- Assemble the explicit compensator from its initial value, predictability, and the
    -- Compensated-square martingale.
    refine ⟨?_, hAPredictable, martingale_of_condExp_sub_eq_zero_nat hMadiff ?_ hCondZero⟩
    · ext ω
      simp [moranPredictableQuadraticVariation]
    · intro n
      exact (hMsq n).sub (hAint n)

/-- Under each starting law of a discrete Moran realization, the canonical square variation of
the frequency martingale agrees almost everywhere at each fixed time with the cumulative
Moran variance. -/
theorem moranPredictableQuadraticVariation_eq
    (i : Fin (N + 1)) (n : ℕ) :
    squareVariation (fun k ω ↦ moranFrequency N (X k ω)) (processFiltration X)
        (P i : Measure Ω) n =ᵐ[(P i : Measure Ω)]
      moranPredictableQuadraticVariation N X n := by
  -- The square-variation witness identifies the canonical square variation with the explicit Moran
  -- compensator at every fixed time.
  exact
    IsSquareVariationProcess.predictablePart_sq_ae_eq
      (moranPredictableQuadraticVariation_isSquareVariationProcess
        (N := N) (P := P) (X := X) i)
      (moranFrequency_squareIntegrable (N := N) (P := P) (X := X) i)
      n

end

/-- The conditional variance of the one-step frequency increment in the Moran model,
expressed in terms of the current frequency and population size. -/
@[expose] def moranSquareVariationDensity (N : ℕ+) : Fin (N + 1) → ℝ :=
  fun i ↦ ((2 : ℝ) / (N : ℝ) ^ (2 : ℕ)) * moranFrequency N i * (1 - moranFrequency N i)

/-- The Moran frequency map is injective because all states are scaled
by the same positive population size `N`. -/
private lemma moranFrequency_injective (N : ℕ+) :
    Function.Injective (moranFrequency N) := by
  intro i j hij
  apply Fin.ext
  have hmul := congrArg (fun t : ℝ ↦ t * (N : ℝ)) hij
  have hcast : (i : ℝ) = (j : ℝ) := by
    -- Proof comment: multiplying by the common nonzero denominator `N` recovers the underlying
    -- count coordinates.
    simpa [moranFrequency, N.ne_zero] using hmul
  exact_mod_cast hcast

/-- Every nonzero Moran row entry lies at the successor, the current
state, or the predecessor. -/
private lemma moranTransitionMatrix_support (N : ℕ+) {i j : Fin (N + 1)}
    (hij : moranTransitionMatrix N i j ≠ 0) :
    (j : ℕ) = (i : ℕ) + 1 ∨ j = i ∨ (i : ℕ) = (j : ℕ) + 1 := by
  by_cases hsucc : (j : ℕ) = (i : ℕ) + 1
  · exact Or.inl hsucc
  by_cases hstay : j = i
  · exact Or.inr (Or.inl hstay)
  by_cases hpred : (i : ℕ) = (j : ℕ) + 1
  · exact Or.inr (Or.inr hpred)
  -- Proof comment: once the successor, stay, and predecessor branches are all ruled out, the
  -- defining `if`-chain for `moranTransitionMatrix` forces the row entry to vanish.
  · simp [moranTransitionMatrix, hsucc, hstay, hpred] at hij

/-- On a finite stochastic row, centered first and second moments
around `c` determine the corresponding raw first and second moments. -/
private lemma centeredRowMoments_to_rawMoments
    {α : Type*} [Fintype α] {r : α → ℝ≥0∞} {φ : α → ℝ} {c v : ℝ}
    (hr : ∑' y : α, (r y).toReal = 1)
    (hcentered : ∑' y : α, (φ y - c) * (r y).toReal = 0)
    (hsq : ∑' y : α, ((φ y - c) ^ (2 : ℕ)) * (r y).toReal = v) :
    (∑' y : α, φ y * (r y).toReal = c) ∧
      (∑' y : α, (φ y) ^ (2 : ℕ) * (r y).toReal = c ^ (2 : ℕ) + v) := by
  rw [tsum_fintype] at hr hcentered hsq ⊢
  have hcentered' :
      (∑ y : α, φ y * (r y).toReal) - c * ∑ y : α, (r y).toReal = 0 := by
    -- Proof comment: expand the centered first moment and factor out the constant center `c`.
    calc
      (∑ y : α, φ y * (r y).toReal) - c * ∑ y : α, (r y).toReal
          = (∑ y : α, φ y * (r y).toReal) - ∑ y : α, c * (r y).toReal := by
              rw [← Finset.mul_sum]
      _ = ∑ y : α, (φ y * (r y).toReal - c * (r y).toReal) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ y : α, (φ y - c) * (r y).toReal := by
            refine Finset.sum_congr rfl ?_
            intro y _
            ring
      _ = 0 := hcentered
  have hrawMean : ∑ y : α, φ y * (r y).toReal = c := by
    -- Proof comment: the centered first moment vanishes, so the raw mean equals the center `c`.
    calc
      ∑ y : α, φ y * (r y).toReal = c * ∑ y : α, (r y).toReal := by
        linarith [hcentered']
      _ = c := by
            rw [hr]
            ring
  have hsq' :
      (∑ y : α, (φ y) ^ (2 : ℕ) * (r y).toReal) -
          (2 * c) * ∑ y : α, φ y * (r y).toReal +
          c ^ (2 : ℕ) * ∑ y : α, (r y).toReal = v := by
    -- Proof comment: expand the centered square and separate the quadratic, linear, and constant
    -- contributions.
    calc
      (∑ y : α, (φ y) ^ (2 : ℕ) * (r y).toReal) -
          (2 * c) * ∑ y : α, φ y * (r y).toReal +
          c ^ (2 : ℕ) * ∑ y : α, (r y).toReal
          = (∑ y : α, (φ y) ^ (2 : ℕ) * (r y).toReal) -
              ∑ y : α, (2 * c) * (φ y * (r y).toReal) +
              ∑ y : α, c ^ (2 : ℕ) * (r y).toReal := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ y : α,
            ((φ y) ^ (2 : ℕ) * (r y).toReal - (2 * c) * (φ y * (r y).toReal)) +
              ∑ y : α, c ^ (2 : ℕ) * (r y).toReal := by
              rw [← Finset.sum_sub_distrib]
      _ = ∑ y : α,
            (((φ y) ^ (2 : ℕ) * (r y).toReal - (2 * c) * (φ y * (r y).toReal)) +
              c ^ (2 : ℕ) * (r y).toReal) := by
              rw [← Finset.sum_add_distrib]
      _ = ∑ y : α, ((φ y - c) ^ (2 : ℕ)) * (r y).toReal := by
            refine Finset.sum_congr rfl ?_
            intro y _
            ring
      _ = v := hsq
  constructor
  · simpa [tsum_fintype] using hrawMean
  · -- Proof comment: substituting the recovered raw mean and row mass into the expanded centered
    -- square identity yields the raw second moment.
    have hsqRaw :
        ∑ y : α, (φ y) ^ (2 : ℕ) * (r y).toReal =
          v + (2 * c) * ∑ y : α, φ y * (r y).toReal - c ^ (2 : ℕ) * ∑ y : α, (r y).toReal := by
      linarith [hsq']
    calc
      ∑' y : α, (φ y) ^ (2 : ℕ) * (r y).toReal
          = ∑ y : α, (φ y) ^ (2 : ℕ) * (r y).toReal := by rw [tsum_fintype]
      _ = v + (2 * c) * ∑ y : α, φ y * (r y).toReal - c ^ (2 : ℕ) * ∑ y : α, (r y).toReal :=
            hsqRaw
      _ = c ^ (2 : ℕ) + v := by
            rw [hrawMean, hr]
            ring

/-- Auxiliary Moran rowwise uniqueness statement: at a fixed Moran count state `i`, the zero
drift and the square-variation density determine the transition row to be the
corresponding row of `moranTransitionMatrix N`. -/
theorem moranTransitionMatrix_row_of_squareVariationFormula
    {N : ℕ+} {p : Fin (N + 1) → Fin (N + 1) → ℝ≥0∞} (hp : IsStochasticMatrix p)
    {i : Fin (N + 1)}
    (h_support : ∀ j : Fin (N + 1), p i j ≠ 0 →
      (j : ℕ) = (i : ℕ) + 1 ∨ j = i ∨ (i : ℕ) = (j : ℕ) + 1)
    (hd :
      ∑' j : Fin (N + 1), ((moranFrequency N j - moranFrequency N i) * (p i j).toReal) = 0)
    (hf :
      ∑' j : Fin (N + 1),
        (((moranFrequency N j - moranFrequency N i) ^ (2 : ℕ)) * (p i j).toReal) =
          moranSquareVariationDensity N i) :
    p i = moranTransitionMatrix N i := by
  let q : Fin (N + 1) → Fin (N + 1) → ℝ≥0∞ := moranTransitionMatrix N
  have hq : IsStochasticMatrix q := by
    simpa [q] using moranTransitionMatrix_isStochasticMatrix (N := N)
  have hpRaw :
      (∑' j : Fin (N + 1), moranFrequency N j * (p i j).toReal = moranFrequency N i) ∧
        (∑' j : Fin (N + 1), (moranFrequency N j) ^ (2 : ℕ) * (p i j).toReal =
          moranFrequency N i ^ (2 : ℕ) + moranSquareVariationDensity N i) := by
    -- Proof comment: the hypotheses `hd` and `hf` are centered moments, so first recover the
    -- corresponding raw first and second moments of the unknown row.
    exact
      centeredRowMoments_to_rawMoments
        (hr := hp.tsum_toReal_eq_one i)
        (φ := moranFrequency N) (c := moranFrequency N i) (v := moranSquareVariationDensity N i)
        hd hf
  have hqRaw :
      (∑' j : Fin (N + 1), moranFrequency N j * (q i j).toReal = moranFrequency N i) ∧
        (∑' j : Fin (N + 1), (moranFrequency N j) ^ (2 : ℕ) * (q i j).toReal =
          moranFrequency N i ^ (2 : ℕ) + moranSquareVariationDensity N i) := by
    exact ⟨by simpa [q, tsum_fintype] using moranFrequencyMeanStep N i,
      by simpa [q, tsum_fintype, moranSquareVariationDensity] using
        moranFrequencySquareMeanStep (N := N) i⟩
  rcases hpRaw with ⟨hpMean, hpSq⟩
  rcases hqRaw with ⟨hqMean, hqSq⟩
  have hMeanEq :
      ∑' j : Fin (N + 1), moranFrequency N j * (p i j).toReal =
        ∑' j : Fin (N + 1), moranFrequency N j * (q i j).toReal := by
    exact hpMean.trans hqMean.symm
  have hSqEq :
      ∑' j : Fin (N + 1), (moranFrequency N j) ^ (2 : ℕ) * (p i j).toReal =
        ∑' j : Fin (N + 1), (moranFrequency N j) ^ (2 : ℕ) * (q i j).toReal := by
    exact hpSq.trans hqSq.symm
  by_cases hzero : (i : ℕ) = 0
  · let jsucc : Fin (N + 1) := ⟨(i : ℕ) + 1, by simp [hzero]⟩
    have hpAx : ∀ j : Fin (N + 1), p i j ≠ 0 → j = jsucc ∨ j = i ∨ j = i := by
      intro j hj
      rcases h_support j hj with hsucc | hstay | hpred
      · exact Or.inl (Fin.ext hsucc)
      · exact Or.inr (Or.inl hstay)
      · omega
    have hqAx : ∀ j : Fin (N + 1), q i j ≠ 0 → j = jsucc ∨ j = i ∨ j = i := by
      intro j hj
      rcases moranTransitionMatrix_support N hj with hsucc | hstay | hpred
      · exact Or.inl (Fin.ext hsucc)
      · exact Or.inr (Or.inl hstay)
      · omega
    -- Proof comment: at the lower boundary the common three-point support degenerates to the pair
    -- `{i, i+1}`, and the finished reconstruction lemma handles that duplicate automatically.
    simpa [q] using
      (row_eq_of_threePointSupport_of_moments_eq
        (φ := moranFrequency N) (moranFrequency_injective N) hp hq hpAx hqAx hMeanEq hSqEq)
  · by_cases hsucc : (i : ℕ) + 1 < N + 1
    · let jsucc : Fin (N + 1) := ⟨(i : ℕ) + 1, hsucc⟩
      let jpred : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hpAx : ∀ j : Fin (N + 1), p i j ≠ 0 → j = jsucc ∨ j = i ∨ j = jpred := by
        intro j hj
        rcases h_support j hj with hnext | hstay | hprev
        · exact Or.inl (Fin.ext hnext)
        · exact Or.inr (Or.inl hstay)
        · have hjpred : (j : ℕ) = (i : ℕ) - 1 := by omega
          exact Or.inr (Or.inr (Fin.ext hjpred))
      have hqAx : ∀ j : Fin (N + 1), q i j ≠ 0 → j = jsucc ∨ j = i ∨ j = jpred := by
        intro j hj
        rcases moranTransitionMatrix_support N hj with hnext | hstay | hprev
        · exact Or.inl (Fin.ext hnext)
        · exact Or.inr (Or.inl hstay)
        · have hjpred : (j : ℕ) = (i : ℕ) - 1 := by omega
          exact Or.inr (Or.inr (Fin.ext hjpred))
      -- Proof comment: in the genuine interior case the common support is the predecessor/self/
      -- successor triple, so the three-moment reconstruction lemma applies directly.
      simpa [q] using
        (row_eq_of_threePointSupport_of_moments_eq
          (φ := moranFrequency N) (moranFrequency_injective N) hp hq hpAx hqAx hMeanEq
          hSqEq)
    · have hiVal : (i : ℕ) = N := by omega
      have hi : i = Fin.last N := Fin.ext hiVal
      let jpred : Fin (N + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hpAx : ∀ j : Fin (N + 1), p i j ≠ 0 → j = i ∨ j = i ∨ j = jpred := by
        intro j hj
        rcases h_support j hj with hnext | hstay | hprev
        · omega
        · exact Or.inl hstay
        · have hjpred : (j : ℕ) = (i : ℕ) - 1 := by omega
          exact Or.inr (Or.inr (Fin.ext hjpred))
      have hqAx : ∀ j : Fin (N + 1), q i j ≠ 0 → j = i ∨ j = i ∨ j = jpred := by
        intro j hj
        rcases moranTransitionMatrix_support N hj with hnext | hstay | hprev
        · omega
        · exact Or.inl hstay
        · have hjpred : (j : ℕ) = (i : ℕ) - 1 := by omega
          exact Or.inr (Or.inr (Fin.ext hjpred))
      -- Proof comment: at the upper boundary the support degenerates to `{i-1, i}`, which the
      -- duplicate-aware reconstruction lemma again handles automatically.
      simpa [q, hi] using
        (row_eq_of_threePointSupport_of_moments_eq
          (φ := moranFrequency N) (moranFrequency_injective N) hp hq hpAx hqAx hMeanEq
          hSqEq)

-- Proof sketch: apply the rowwise Moran uniqueness statement at each state `i`.
/-- A stochastic matrix with Moran nearest-neighbor support, zero frequency drift, and
the Moran square-variation density is the canonical Moran transition matrix. -/
theorem moranTransitionMatrix_eq_of_squareVariationFormula
    {N : ℕ+} {p : Fin (N + 1) → Fin (N + 1) → ℝ≥0∞} (hp : IsStochasticMatrix p)
    (h_support :
      ∀ i : Fin (N + 1), ∀ j : Fin (N + 1), p i j ≠ 0 →
        (j : ℕ) = (i : ℕ) + 1 ∨ j = i ∨ (i : ℕ) = (j : ℕ) + 1)
    (hd :
      ∀ i : Fin (N + 1),
        ∑' j : Fin (N + 1), ((moranFrequency N j - moranFrequency N i) * (p i j).toReal) = 0)
    (hf :
      ∀ i : Fin (N + 1),
        ∑' j : Fin (N + 1),
          (((moranFrequency N j - moranFrequency N i) ^ (2 : ℕ)) * (p i j).toReal) =
            moranSquareVariationDensity N i) :
    p = moranTransitionMatrix N := by
  -- Proof comment: the rowwise Moran characterization already identifies each row `p i`.
  funext i
  exact moranTransitionMatrix_row_of_squareVariationFormula hp (h_support i) (hd i) (hf i)

end ProbabilityTheory
