module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.IntegerProgramming.ZeroOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Binary selectors

A binary integer vector whose coordinates sum to one has a unique active
coordinate. Every weighted sum against that vector evaluates to the weight at
the active coordinate. The file also relates Boolean assignments to their
integer encodings and constructs a one-hot vector for each choice of coordinate.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 4.
-/

public section

open scoped BigOperators
open ReasLib.Optimization.IntegerProgramming

/-- A binary vector whose coordinates sum to `1` has a unique active coordinate. -/
theorem binary_one_hot_selector
    {k : ℕ}
    (δ : Fin k → ℤ)
    (hδ_binary : is_zero_one_vector (fun i ↦ (δ i : ℝ)))
    (hδ_sum : ∑ i : Fin k, δ i = 1) :
    ∃! j : Fin k, δ j = 1 := by
  have hδ_binary_int : ∀ i : Fin k, δ i = 0 ∨ δ i = 1 := by
    intro i
    rcases is_zero_one_vector.apply hδ_binary i with hzero | hone
    · left
      have hzero_real : (δ i : ℝ) = 0 := by
        simpa using hzero
      have hzero' : δ i = 0 := by
        exact_mod_cast hzero_real
      exact hzero'
    · right
      have hone_real : (δ i : ℝ) = 1 := by
        simpa using hone
      have hone' : δ i = 1 := by
        exact_mod_cast hone_real
      exact hone'
  have hδ_nonneg : ∀ i : Fin k, 0 ≤ δ i := by
    intro i
    rcases hδ_binary_int i with hzero | hone
    · simp [hzero]
    · simp [hone]
  have h_exists_ne_zero : ∃ j : Fin k, δ j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsum_zero : ∑ i : Fin k, δ i = 0 := by
      simp [hnone]
    linarith
  rcases h_exists_ne_zero with ⟨j, hj_ne_zero⟩
  have hj_one : δ j = 1 := by
    rcases hδ_binary_int j with hzero | hone
    · exact False.elim (hj_ne_zero hzero)
    · exact hone
  refine ⟨j, hj_one, ?_⟩
  intro i hi_one
  by_cases hij : i = j
  · exact hij
  let rest : ℤ := Finset.sum (Finset.univ.erase j) fun t : Fin k ↦ δ t
  have hsplit : rest + δ j = ∑ t : Fin k, δ t := by
    unfold rest
    simpa [add_comm] using
      (Finset.sum_erase_add (fun t : Fin k ↦ δ t) (Finset.mem_univ j))
  have hrest_zero : rest = 0 := by
    rw [hδ_sum] at hsplit
    rw [hj_one] at hsplit
    omega
  have hi_mem : i ∈ Finset.univ.erase j := by
    simp [hij]
  have hi_le_rest : δ i ≤ rest := by
    unfold rest
    refine Finset.single_le_sum ?_ hi_mem
    intro t ht
    exact hδ_nonneg t
  have hi_zero : δ i = 0 := by
    have hi_nonneg : 0 ≤ δ i := hδ_nonneg i
    rw [hrest_zero] at hi_le_rest
    linarith
  exact False.elim (by omega)

/-- Encode a Boolean assignment as its integer `0/1` vector. -/
@[expose] def binary_assignment_to_int
    {q : ℕ} (β : Fin q → Bool) : Fin q → ℤ :=
  fun j ↦ if β j then 1 else 0

/-- The integer encoding of a Boolean assignment is a `0/1` vector. -/
lemma binary_assignment_to_int_is_zero_one_vector
    {q : ℕ} (β : Fin q → Bool) :
    is_zero_one_vector (fun j ↦ ((binary_assignment_to_int β) j : ℝ)) := by
  -- Each coordinate is definitionally either `0` or `1`.
  rw [is_zero_one_vector_iff]
  intro j
  by_cases hβ : β j
  · right
    simp [binary_assignment_to_int, hβ]
  · left
    simp [binary_assignment_to_int, hβ]

/-- Every integral `0/1` vector comes from a Boolean assignment. -/
lemma exists_binary_assignment_eq_of_zero_one_integer_vector
    {q : ℕ} {z : Fin q → ℤ}
    (hz : is_zero_one_vector (fun j ↦ (z j : ℝ))) :
    ∃ β : Fin q → Bool, z = binary_assignment_to_int β := by
  let β : Fin q → Bool := fun j ↦ decide (z j = 1)
  refine ⟨β, funext ?_⟩
  intro j
  by_cases h1 : z j = 1
  · -- If the coordinate is `1`, the Boolean decoder sends it back to `true`.
    simp [β, binary_assignment_to_int, h1]
  · -- Otherwise the zero-one hypothesis forces the coordinate to be `0`.
    have hzj := is_zero_one_vector.apply hz j
    rcases hzj with hz0 | hz1
    · have hz0' : z j = 0 := by
        have hz0_real : (z j : ℝ) = 0 := by
          simpa using hz0
        exact_mod_cast hz0_real
      simp [β, binary_assignment_to_int, hz0']
    · have hz1' : z j = 1 := by
        have hz1_real : (z j : ℝ) = 1 := by
          simpa using hz1
        exact_mod_cast hz1_real
      exact False.elim (h1 hz1')

/-- The one-hot integer vector activating coordinate `j`. -/
@[expose] def one_hot_integer_vector
    {k : ℕ} (j : Fin k) : Fin k → ℤ :=
  fun i ↦ if i = j then 1 else 0

/-- The one-hot vector is a binary vector. -/
lemma one_hot_integer_vector_is_zero_one_vector
    {k : ℕ} (j : Fin k) :
    is_zero_one_vector (fun i ↦ ((one_hot_integer_vector j) i : ℝ)) := by
  -- Each coordinate is definitionally either the active `1` or an inactive `0`.
  rw [is_zero_one_vector_iff]
  intro i
  by_cases hij : i = j
  · right
    simp [one_hot_integer_vector, hij]
  · left
    simp [one_hot_integer_vector, hij]

/-- The one-hot vector has total sum `1`. -/
lemma sum_one_hot_integer_vector
    {k : ℕ} (j : Fin k) :
    ∑ i : Fin k, one_hot_integer_vector j i = 1 := by
  -- Only the active coordinate contributes to the sum.
  rw [Finset.sum_eq_single j]
  · simp [one_hot_integer_vector]
  · intro i _ hij
    simp [one_hot_integer_vector, hij]
  · simp

/-- A binary selector with total sum `1` collapses any weighted sum to
the active coordinate. -/
lemma weightedSelectorSum_eq_active
    {k : ℕ}
    {δ : Fin k → ℤ}
    {a : Fin k → ℝ}
    {j : Fin k}
    (hδ_binary : is_zero_one_vector (fun i ↦ (δ i : ℝ)))
    (hδ_sum : ∑ i : Fin k, δ i = 1)
    (hj : δ j = 1) :
    ∑ i : Fin k, a i * (δ i : ℝ) = a j := by
  -- First identify `j` as the unique active selector coordinate.
  obtain ⟨j0, hj0, hj0_unique⟩ := binary_one_hot_selector δ hδ_binary hδ_sum
  have hj_eq : j = j0 := hj0_unique j hj
  subst hj_eq
  -- Every inactive coordinate contributes a zero factor to the weighted sum.
  rw [Finset.sum_eq_single j]
  · simp [hj0]
  · intro i _ hij
    have hi_ne_one : δ i ≠ 1 := by
      intro hi_one
      exact hij (hj0_unique i hi_one)
    have hi_zero : (δ i : ℝ) = 0 := by
      rcases is_zero_one_vector.apply hδ_binary i with hi_zero | hi_one
      · exact hi_zero
      · have hi_one_int : δ i = 1 := by
          have hi_one_real : (δ i : ℝ) = 1 := by
            simpa using hi_one
          exact_mod_cast hi_one_real
        exact False.elim (hi_ne_one hi_one_int)
    simp [hi_zero]
  · simp

/-- A binary selector with total sum `1` vanishes away from its unique
active coordinate. -/
lemma binarySelector_eq_zero_of_ne_active
    {k : ℕ}
    {δ : Fin k → ℤ}
    (hδ_binary : is_zero_one_vector (fun i ↦ (δ i : ℝ)))
    (hδ_sum : ∑ i : Fin k, δ i = 1)
    {j i : Fin k}
    (hj : δ j = 1)
    (hij : i ≠ j) :
    δ i = 0 := by
  obtain ⟨j0, hj0, hj0_unique⟩ := binary_one_hot_selector δ hδ_binary hδ_sum
  have hj_eq : j = j0 := hj0_unique j hj
  rcases is_zero_one_vector.apply hδ_binary i with hi_zero | hi_one
  · have hi_zero_real : (δ i : ℝ) = 0 := by
      simpa using hi_zero
    exact_mod_cast hi_zero_real
  · have hi_one_int : δ i = 1 := by
      have hi_one_real : (δ i : ℝ) = 1 := by
        simpa using hi_one
      exact_mod_cast hi_one_real
    have hi_eq : i = j0 := hj0_unique i hi_one_int
    exact False.elim (hij (hi_eq.trans hj_eq.symm))
