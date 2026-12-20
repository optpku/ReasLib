/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict feasibility of selected inequalities

If each selected row of a feasible finite system is strict at some
feasible point, averaging those witnesses gives one feasible point strict
on all selected rows. Strictness on every row implies membership in the
interior.

A separate shift lemma restores omitted inequalities by moving far enough
in a direction that leaves the retained row values fixed and decreases
each omitted row value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 3.7.
-/

open scoped Matrix

public section

/-- Evaluating a row of a real matrix on the average of a finite family of vectors
gives the corresponding average of their row values. -/
lemma Matrix.mulVec_finset_average_apply
    {m n : ℕ}
    {ι : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (s : Finset ι)
    (y : ι → Fin n → ℝ)
    (k : Fin m) :
    (A *ᵥ (((s.card : ℝ)⁻¹) • ∑ j ∈ s, y j)) k =
      (s.card : ℝ)⁻¹ * ∑ j ∈ s, (A *ᵥ y j) k := by
  -- Expand the matrix action using linearity, then evaluate the resulting function at `k`.
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp [Pi.smul_apply]

/-- The average of a nonempty finite family of feasible points for a real matrix
inequality system belongs to its primal feasible region. -/
lemma LinearProgramming.average_mem_primal_feasible_region
    {m n : ℕ}
    {ι : Type*}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Finset ι)
    (hs : s.Nonempty)
    (y : ι → Fin n → ℝ)
    (hy : ∀ j ∈ s, A *ᵥ y j ≤ b) :
    ((s.card : ℝ)⁻¹) • ∑ j ∈ s, y j ∈ primal_feasible_region A b := by
  -- Prove feasibility rowwise after rewriting each row as an average of feasible row values.
  apply (mem_primal_feasible_region_iff A b _).2
  intro k
  have hcard_pos : 0 < (s.card : ℝ) := by
    exact_mod_cast hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_ne_zero
  have hinv_nonneg : 0 ≤ (s.card : ℝ)⁻¹ := by
    exact inv_nonneg.mpr hcard_pos.le
  have hsum_le : ∑ j ∈ s, (A *ᵥ y j) k ≤ s.card • b k := by
    refine Finset.sum_le_card_nsmul s (fun j ↦ (A *ᵥ y j) k) (b k) ?_
    intro j hj
    exact hy j hj k
  rw [Matrix.mulVec_finset_average_apply]
  calc
    (s.card : ℝ)⁻¹ * ∑ j ∈ s, (A *ᵥ y j) k
        ≤ (s.card : ℝ)⁻¹ * (s.card • b k) := by
          exact mul_le_mul_of_nonneg_left hsum_le hinv_nonneg
    _ = (s.card : ℝ)⁻¹ * ((s.card : ℝ) * b k) := by
          rw [nsmul_eq_mul]
    _ = ((s.card : ℝ)⁻¹ * (s.card : ℝ)) * b k := by
          ring
    _ = b k := by
          simp [hcard_ne]

/-- If every member of a nonempty finite family is feasible and the member indexed by
a specified row satisfies that row strictly, the average also satisfies that row strictly. -/
lemma LinearProgramming.strict_row_of_feasible_average
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (s : Finset (Fin m))
    (hs : s.Nonempty)
    (y : Fin m → Fin n → ℝ)
    (i : Fin m)
    (hi : i ∈ s)
    (hy : ∀ j ∈ s, A *ᵥ y j ≤ b)
    (hstrict : (A *ᵥ y i) i < b i) :
    (A *ᵥ (((s.card : ℝ)⁻¹) • ∑ j ∈ s, y j)) i < b i := by
  -- Sum the row inequalities and keep the witness row strictly below `b i`.
  have hcard_pos : 0 < (s.card : ℝ) := by
    exact_mod_cast hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast hs.card_ne_zero
  have hinv_pos : 0 < (s.card : ℝ)⁻¹ := by
    exact inv_pos.mpr hcard_pos
  have hsum_lt : ∑ j ∈ s, (A *ᵥ y j) i < ∑ _j ∈ s, b i := by
    refine Finset.sum_lt_sum ?_ ?_
    · intro j hj
      exact hy j hj i
    · exact ⟨i, hi, hstrict⟩
  rw [Matrix.mulVec_finset_average_apply]
  calc
    (s.card : ℝ)⁻¹ * ∑ j ∈ s, (A *ᵥ y j) i
        < (s.card : ℝ)⁻¹ * ∑ _j ∈ s, b i := by
          exact mul_lt_mul_of_pos_left hsum_lt hinv_pos
    _ = (s.card : ℝ)⁻¹ * (s.card • b i) := by
          rw [Finset.sum_const]
    _ = (s.card : ℝ)⁻¹ * ((s.card : ℝ) * b i) := by
          rw [nsmul_eq_mul]
    _ = ((s.card : ℝ)⁻¹ * (s.card : ℝ)) * b i := by
          ring
    _ = b i := by
          simp [hcard_ne]

/-- If each row in a finite selection is strict at some point of a nonempty primal
feasible region, one point in the region satisfies all selected rows strictly. -/
theorem exists_mem_polyhedron_le_set_strict_on_finset
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I_lt : Finset (Fin m))
    (h_nonempty : Set.Nonempty (primal_feasible_region A b))
    (h_strict :
      ∀ i ∈ I_lt,
        ∃ x ∈ primal_feasible_region A b, (A *ᵥ x) i < b i) :
    ∃ x ∈ primal_feasible_region A b, ∀ i ∈ I_lt, (A *ᵥ x) i < b i := by
  classical
  obtain ⟨x₀, hx₀_mem⟩ := h_nonempty
  by_cases hI : I_lt.Nonempty
  · let xSel : Fin m → Fin n → ℝ := fun i ↦
      if hi : i ∈ I_lt then Classical.choose (h_strict i hi) else x₀
    let xbar : Fin n → ℝ := ((I_lt.card : ℝ)⁻¹) • ∑ j ∈ I_lt, xSel j
    have hxSel_mem : ∀ i ∈ I_lt, A *ᵥ xSel i ≤ b := by
      -- On rows from `I_lt`, `xSel` is the chosen feasible witness.
      intro i hi
      simpa [xSel, hi] using
        (mem_primal_feasible_region_iff A b _).1 (Classical.choose_spec (h_strict i hi)).1
    have hxSel_strict : ∀ i ∈ I_lt, (A *ᵥ xSel i) i < b i := by
      -- The chosen witness for row `i` is strict exactly in that row.
      intro i hi
      simpa [xSel, hi] using (Classical.choose_spec (h_strict i hi)).2
    have hxbar_mem : xbar ∈ primal_feasible_region A b := by
      -- Averaging feasible witnesses preserves feasibility.
      unfold xbar
      exact LinearProgramming.average_mem_primal_feasible_region A b I_lt hI xSel hxSel_mem
    have hxbar_strict : ∀ i ∈ I_lt, (A *ᵥ xbar) i < b i := by
      -- In each strict row, its own strict witness keeps the average strictly below `b`.
      intro i hi
      unfold xbar
      exact LinearProgramming.strict_row_of_feasible_average A b I_lt hI xSel i hi
        hxSel_mem (hxSel_strict i hi)
    exact ⟨xbar, hxbar_mem, hxbar_strict⟩
  · have hI_empty : I_lt = ∅ := by
      exact Finset.not_nonempty_iff_eq_empty.mp hI
    refine ⟨x₀, hx₀_mem, ?_⟩
    -- When `I_lt` is empty, the strict-row condition is vacuous.
    intro i hi
    rw [hI_empty] at hi
    exact False.elim (Finset.notMem_empty i hi)

/-- Once a common decreasing direction is available, a sufficiently large nonnegative shift along
it restores all omitted inequalities simultaneously. -/
lemma exists_feasible_shift_of_common_drop_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I' : Set (Fin m))
    {y d : Fin n → ℝ}
    (hy : ∀ i : Fin m, i ∈ I' → (A *ᵥ y) i ≤ b i)
    (hd_zero : ∀ j : Fin m, j ∈ I' → (A *ᵥ d) j = 0)
    (hd_strict : ∀ j : Fin m, j ∉ I' → (A *ᵥ d) j < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i : Fin m, (A *ᵥ (y + t • d)) i ≤ b i := by
  classical
  let threshold : Fin m → ℝ := fun i ↦
    if hi : i ∈ I' then
      0
    else
      max 0 (((A *ᵥ y) i - b i) / (-(A *ᵥ d) i))
  let t : ℝ := ∑ i : Fin m, threshold i
  refine ⟨t, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ ↦ by
      by_cases hi : i ∈ I'
      · simp [threshold, hi]
      · simp [threshold, hi]
  · intro i
    have ht_ge : threshold i ≤ t := by
      exact Finset.univ.single_le_sum
        (fun j _ ↦ by
          by_cases hj : j ∈ I'
          · simp [threshold, hj]
          · simp [threshold, hj])
        (by simp)
    by_cases hi : i ∈ I'
    · have hrow_zero : (A *ᵥ d) i = 0 := hd_zero i hi
      calc
        (A *ᵥ (y + t • d)) i
            = (A *ᵥ y) i + t * (A *ᵥ d) i := by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul]
                simp
        _ = (A *ᵥ y) i := by simp [hrow_zero]
        _ ≤ b i := hy i hi
    · have hden_pos : 0 < -(A *ᵥ d) i := by
        linarith [hd_strict i hi]
      have hratio_le_threshold :
          ((A *ᵥ y) i - b i) / (-(A *ᵥ d) i) ≤ threshold i := by
        simp [threshold, hi]
      have hratio_le_t :
          ((A *ᵥ y) i - b i) / (-(A *ᵥ d) i) ≤ t :=
        le_trans hratio_le_threshold ht_ge
      have hscaled :
          (A *ᵥ y) i - b i ≤ t * (-(A *ᵥ d) i) := by
        exact (div_le_iff₀ hden_pos).mp hratio_le_t
      calc
        (A *ᵥ (y + t • d)) i
            = (A *ᵥ y) i + t * (A *ᵥ d) i := by
                rw [Matrix.mulVec_add, Matrix.mulVec_smul]
                simp
        _ ≤ b i := by
          nlinarith

section

variable {p : ℕ}

/-- Strict satisfaction of every row of a finite linear inequality system puts the point
in the ambient interior of the feasible set. -/
lemma strictRows_memInterior_linearInequalitySet
    {ι : Type*}
    [Fintype ι]
    [DecidableEq ι]
    {A : Matrix ι (Fin p) ℝ}
    {b : ι → ℝ}
    {x : Fin p → ℝ}
    (hstrict : ∀ i : ι, Matrix.mulVec A x i < b i) :
    x ∈ interior {y : Fin p → ℝ | Matrix.mulVec A y ≤ b} := by
  let U : Set (Fin p → ℝ) := {y | ∀ i : ι, Matrix.mulVec A y i < b i}
  have hU_eq :
      U = ⋂ i : ι, {y : Fin p → ℝ | Matrix.mulVec A y i < b i} := by
    ext y
    simp [U]
  have hU_open : IsOpen U := by
    -- The strict feasible set is a finite intersection of open row halfspaces.
    rw [hU_eq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have hrowContinuous : Continuous fun y : Fin p → ℝ ↦ Matrix.mulVec A y i := by
      continuity
    exact isOpen_lt hrowContinuous continuous_const
  have hxU : x ∈ U := hstrict
  have hU_subset : U ⊆ {y : Fin p → ℝ | Matrix.mulVec A y ≤ b} := by
    intro y hy i
    exact (hy i).le
  -- The open strict-feasibility neighborhood witnesses interior membership.
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_subset

end
