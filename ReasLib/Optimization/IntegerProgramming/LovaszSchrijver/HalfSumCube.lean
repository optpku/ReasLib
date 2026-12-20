/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IterationRank
public import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver
import ReasLib.Optimization.IntegerProgramming.LovaszSchrijver.SingletonMoment
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semidefinite Lovász–Schrijver rank of the half-sum cube

Intersect the unit cube in dimension `n` with the halfspace where the
coordinate sum is at least one half. The integer hull requires a sum
of at least one. For positive `n` and `k ≤ n`, the constant point with
coordinates `1 / (2 * n - k)` survives `k` semidefinite Lovász–Schrijver
rounds. Its sum is below one for `k < n`, giving a rank lower bound
of `n`. The induction uses points with prescribed zero coordinates
and certificates built from singleton moment matrices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 10.6.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ReasLib.Optimization.IntegerProgramming.HalfSumCube

variable {n : ℕ}

/-- The half-sum cube consists of vectors in the unit cube with coordinate sum at least `1 / 2`. -/
def region
    (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ (1 / 2 : ℝ) ≤ ∑ i : Fin n, x i}

/-- Membership in `region n` is exactly the unit-cube condition together with
the inequality `1 / 2 ≤ ∑_j x_j`. -/
theorem mem_region_iff
    (n : ℕ)
    (x : Fin n → ℝ) :
    x ∈ region n ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ (1 / 2 : ℝ) ≤ ∑ i : Fin n, x i := Iff.rfl

/-- The constant vector with coordinate `1 / (2 * n - k)`, with subtraction in ℕ. -/
noncomputable def uniformPoint
    (n k : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / ((2 * n - k : ℕ) : ℝ)

/-- Every coordinate of `uniformPoint n k` is `1 / (2 n - k)`. -/
theorem uniformPoint_apply
    (n k : ℕ)
    (i : Fin n) :
    uniformPoint n k i = 1 / ((2 * n - k : ℕ) : ℝ) := rfl

/-- The half-sum cube is convex because its box constraints and lower-bound halfspace are convex. -/
lemma convex_region
    (n : ℕ) :
    Convex ℝ (region n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_region_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · intro i
    rcases hx.1 i with ⟨hxi_nonneg, hxi_le⟩
    rcases hy.1 i with ⟨hyi_nonneg, hyi_le⟩
    refine ⟨by
      simp [Pi.add_apply, Pi.smul_apply, add_nonneg,
        mul_nonneg ha hxi_nonneg, mul_nonneg hb hyi_nonneg], ?_⟩
    calc
      (a • x + b • y) i = a * x i + b * y i := by simp [Pi.add_apply, Pi.smul_apply]
      _ ≤ a * 1 + b * 1 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hxi_le ha)
          (mul_le_mul_of_nonneg_left hyi_le hb)
      _ = 1 := by nlinarith
  · calc
      (1 / 2 : ℝ) = a * (1 / 2 : ℝ) + b * (1 / 2 : ℝ) := by nlinarith
      _ ≤ a * ∑ i : Fin n, x i + b * ∑ i : Fin n, y i := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = ∑ i : Fin n, (a • x + b • y) i := by
        simp [Pi.add_apply, Pi.smul_apply, Finset.mul_sum, Finset.sum_add_distrib]

/-- Every positive-semidefinite Lovász–Schrijver iterate of the half-sum cube is convex. -/
private lemma convex_iterate_region
    (n k : ℕ) :
    Convex ℝ ((lovasz_schrijver_N_plus^[k]) (region n)) := by
  induction k with
  | zero =>
      simpa using convex_region n
  | succ k ih =>
      simpa [Function.iterate_succ_apply'] using
        convex_lovaszSchrijverNPlus ((lovasz_schrijver_N_plus^[k]) (region n))

/-- Every singleton indicator belongs to the half-sum cube. -/
private lemma single_mem_region
    (i : Fin n) :
    (Pi.single i (1 : ℝ)) ∈ region n := by
  rw [mem_region_iff]
  refine ⟨?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  · calc
      (1 / 2 : ℝ) ≤ 1 := by norm_num
      _ = ∑ j : Fin n, (Pi.single i (1 : ℝ)) j := by
        simp [Pi.single_apply, eq_comm]

/-- Singleton indicators stay in every positive-semidefinite Lovász–Schrijver iterate
of the half-sum cube. -/
private lemma single_mem_iterate
    (i : Fin n)
    (k : ℕ) :
    (Pi.single i (1 : ℝ)) ∈
      (lovasz_schrijver_N_plus^[k]) (region n) := by
  induction k with
  | zero =>
      simpa using single_mem_region (n := n) i
  | succ k ih =>
      -- Binary feasible points survive one more `N₊` step.
      simpa [Function.iterate_succ_apply'] using
        mem_lovaszSchrijverNPlus_of_mem_zeroOnePoints
          ((lovasz_schrijver_N_plus^[k]) (region n))
          ((mem_zero_one_points_iff (Nat.le_refl n)
            ((lovasz_schrijver_N_plus^[k]) (region n))
            ((Pi.single i (1 : ℝ)))).2
            ⟨ih, by
              intro j
              by_cases h : j = i
              · subst h
                simp
              · simp [h]⟩)

/-- The natural-number denominator `2 * n - k - 2 * I.card` of the sparse point. -/
def sparseDenominator
    (n : ℕ)
    (I : Finset (Fin n))
    (k : ℕ) : ℕ :=
  2 * n - k - 2 * I.card

/-- The sparse point is zero on `I` and has constant coordinate `1 / sparseDenominator n I k`
off `I`, with the denominator cast to ℝ. -/
noncomputable def sparsePoint
    (n : ℕ)
    (I : Finset (Fin n))
    (k : ℕ) : Fin n → ℝ :=
  fun j ↦
    if j ∈ I then 0 else 1 / ((sparseDenominator n I k : ℕ) : ℝ)

/-- Coordinates inside the support set vanish on the sparse point. -/
theorem sparsePoint_apply_of_mem
    (I : Finset (Fin n))
    (k : ℕ)
    {j : Fin n}
    (hj : j ∈ I) :
    sparsePoint n I k j = 0 := by
  simp [sparsePoint, hj]

/-- Coordinates outside the support set are constant on the sparse point. -/
theorem sparsePoint_apply_of_not_mem
    (I : Finset (Fin n))
    (k : ℕ)
    {j : Fin n}
    (hj : j ∉ I) :
    sparsePoint n I k j =
      1 / ((sparseDenominator n I k : ℕ) : ℝ) := by
  simp [sparsePoint, hj]

/-- The sparse denominator is positive when `I.card < n` and `I.card + k ≤ n`. -/
private lemma sparseDenominator_pos
    (I : Finset (Fin n))
    (k : ℕ)
    (hIk : I.card + k ≤ n)
    (hIlt : I.card < n) :
    0 < sparseDenominator n I k := by
  dsimp [sparseDenominator]
  omega

/-- The sparse point has nonnegative coordinates when `I.card < n` and `I.card + k ≤ n`. -/
private lemma sparsePoint_nonneg
    (I : Finset (Fin n))
    (k : ℕ)
    (hIk : I.card + k ≤ n)
    (hIlt : I.card < n) :
    ∀ j : Fin n, 0 ≤ sparsePoint n I k j := by
  intro j
  -- Split on whether the coordinate is forced to zero by the support set.
  by_cases hj : j ∈ I
  · simp [sparsePoint, hj]
  · have hden_pos_nat :=
      sparseDenominator_pos (n := n) I k hIk hIlt
    have hden_pos : 0 < ((sparseDenominator n I k : ℕ) : ℝ) := by
      exact_mod_cast hden_pos_nat
    rw [sparsePoint_apply_of_not_mem (n := n) I k hj]
    positivity

/-- The coordinate sum of the sparse point is the cardinality of the complement of `I`
divided by the sparse denominator. -/
lemma sparsePoint_sum
    (I : Finset (Fin n))
    (k : ℕ) :
    ∑ j : Fin n, sparsePoint n I k j =
      (((Finset.univ \ I).card : ℕ) : ℝ) /
        ((sparseDenominator n I k : ℕ) : ℝ) := by
  classical
  let c : ℝ := 1 / ((sparseDenominator n I k : ℕ) : ℝ)
  -- Convert the support-based definition into a sum over the complement of `I`.
  calc
    ∑ j : Fin n, sparsePoint n I k j
        = ∑ j : Fin n, if j ∉ I then c else 0 := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            by_cases hji : j ∈ I
            · simp [sparsePoint, c, hji]
            · simp [sparsePoint, c, hji]
    _ = Finset.sum (Finset.univ.filter (fun j : Fin n ↦ j ∉ I)) (fun _ ↦ c) := by
          symm
          simpa using
            (Finset.sum_filter
              (s := Finset.univ)
              (p := fun j : Fin n ↦ j ∉ I)
              (f := fun _ ↦ c))
    _ = ((Finset.univ.filter (fun j : Fin n ↦ j ∉ I)).card : ℝ) * c := by
          simp
    _ = (((Finset.univ \ I).card : ℕ) : ℝ) /
          ((sparseDenominator n I k : ℕ) : ℝ) := by
          simp [c, Finset.sdiff_eq_filter, div_eq_mul_inv, mul_comm]

/-- The sparse point has coordinate sum at most one when `I.card < n` and `I.card + k ≤ n`. -/
private lemma sparsePoint_sum_le_one
    (I : Finset (Fin n))
    (k : ℕ)
    (hIk : I.card + k ≤ n)
    (hIlt : I.card < n) :
    ∑ j : Fin n, sparsePoint n I k j ≤ 1 := by
  have hden_pos_nat :=
    sparseDenominator_pos (n := n) I k hIk hIlt
  have hden_pos : 0 < ((sparseDenominator n I k : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hcard_eq : (Finset.univ \ I).card = n - I.card := by
    simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin] using
      (Finset.card_compl I)
  have hnum_le_den_nat :
      (Finset.univ \ I).card ≤ sparseDenominator n I k := by
    rw [hcard_eq]
    dsimp [sparseDenominator]
    omega
  have hnum_le_den :
      (((Finset.univ \ I).card : ℕ) : ℝ) ≤
        ((sparseDenominator n I k : ℕ) : ℝ) := by
    exact_mod_cast hnum_le_den_nat
  rw [sparsePoint_sum]
  -- Cross-multiply against the positive denominator.
  refine (div_le_iff₀ hden_pos).2 ?_
  simpa using hnum_le_den

/-- At index zero the sparse point belongs to the half-sum cube if `I.card < n`. -/
private lemma sparsePoint_zero_mem_region
    (I : Finset (Fin n))
    (hIlt : I.card < n) :
    sparsePoint n I 0 ∈ region n := by
  have hIk : I.card + 0 ≤ n := by omega
  have hden_pos_nat :=
    sparseDenominator_pos (n := n) I 0 hIk hIlt
  have hden_pos : 0 < ((sparseDenominator n I 0 : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hden_ge_one : (1 : ℝ) ≤ ((sparseDenominator n I 0 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hden_pos_nat
  rw [mem_region_iff]
  refine ⟨?_, ?_⟩
  · intro j
    refine ⟨sparsePoint_nonneg (n := n) I 0 hIk hIlt j, ?_⟩
    by_cases hj : j ∈ I
    · simp [sparsePoint, hj]
    · rw [sparsePoint_apply_of_not_mem (n := n) I 0 hj]
      have hmul :=
        mul_le_mul_of_nonneg_right hden_ge_one
          (inv_nonneg.mpr (le_of_lt hden_pos))
      have hden_ne : ((sparseDenominator n I 0 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt hden_pos
      simpa [one_div, hden_ne] using hmul
  · have hcard_eq : (Finset.univ \ I).card = n - I.card := by
      simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin] using
        (Finset.card_compl I)
    have hden_eq_nat :
        sparseDenominator n I 0 = 2 * (Finset.univ \ I).card := by
      rw [hcard_eq]
      dsimp [sparseDenominator]
      omega
    have hcard_pos_nat : 0 < (Finset.univ \ I).card := by
      rw [hcard_eq]
      omega
    have hcard_pos : 0 < (((Finset.univ \ I).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_pos_nat
    rw [sparsePoint_sum, hden_eq_nat]
    -- At `k = 0` the sparse-point sum is exactly `1 / 2`.
    have hhalf :
        (((Finset.univ \ I).card : ℕ) : ℝ) /
            (((2 * (Finset.univ \ I).card : ℕ) : ℕ) : ℝ) =
          (1 / 2 : ℝ) := by
      rw [Nat.cast_mul]
      field_simp [hcard_pos.ne']
      ring
    linarith [hhalf]

/-- Replacing stage `k + 1` by stage `k` and adding a fresh index to the zero set
lowers the sparse denominator by one when `I.card + (k + 1) ≤ n`. -/
private lemma sparseDenominator_insert_succ
    (I : Finset (Fin n))
    (k : ℕ)
    {j : Fin n}
    (hIk : I.card + (k + 1) ≤ n)
    (hj : j ∉ I) :
    sparseDenominator n (insert j I) k + 1 =
      sparseDenominator n I (k + 1) := by
  -- Expand both denominators and use the fresh-index cardinality formula.
  dsimp [sparseDenominator]
  rw [Finset.card_insert_of_notMem hj]
  omega

/-- For `I.card + (k + 1) ≤ n` and `j ∉ I`, the successor sparse point is the convex
combination of the singleton at `j` and the preceding sparse point with zero set `insert j I`. -/
lemma sparsePoint_step
    (I : Finset (Fin n))
    (k : ℕ)
    {j : Fin n}
    (hIk : I.card + (k + 1) ≤ n)
    (hj : j ∉ I) :
    sparsePoint n I (k + 1) =
      (1 / ((sparseDenominator n I (k + 1) : ℕ) : ℝ)) •
          (Pi.single j (1 : ℝ)) +
        (1 - 1 / ((sparseDenominator n I (k + 1) : ℕ) : ℝ)) •
          sparsePoint n (insert j I) k := by
  have hIk_insert : (insert j I).card + k ≤ n := by
    rw [Finset.card_insert_of_notMem hj]
    omega
  have hden_insert :=
    sparseDenominator_insert_succ (n := n) I k hIk hj
  -- Compare the coordinates inside `I`, at the fresh index `j`, and outside `insert j I`.
  ext t
  by_cases htj : t = j
  · subst htj
    rw [sparsePoint_apply_of_not_mem (n := n) I (k + 1) hj]
    simp [Pi.add_apply, Pi.smul_apply, sparsePoint]
  · by_cases htI : t ∈ I
    · have htInsert_mem : t ∈ insert j I := by
        simp [Finset.mem_insert, htI]
      have hcoord_zero : (Pi.single j (1 : ℝ) : Fin n → ℝ) t = 0 := by
        rw [Pi.single_apply]
        simp [htj]
      rw [sparsePoint_apply_of_mem (n := n) I (k + 1) htI,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hcoord_zero,
        sparsePoint_apply_of_mem (n := n) (insert j I) k htInsert_mem]
      simp
    · have htInsert : t ∉ insert j I := by
        simp [Finset.mem_insert, htj, htI]
      have hInsertLt : (insert j I).card < n := by
        simpa [Fintype.card_fin] using
          (Finset.card_lt_univ_of_notMem (s := insert j I) htInsert)
      have hIlt : I.card < n := by
        simpa [Fintype.card_fin] using
          (Finset.card_lt_univ_of_notMem (s := I) hj)
      have hden_insert_pos_nat :=
        sparseDenominator_pos (n := n) (insert j I) k hIk_insert hInsertLt
      have hden_pos_nat :=
        sparseDenominator_pos (n := n) I (k + 1) hIk hIlt
      have hden_insert_pos :
          0 < ((sparseDenominator n (insert j I) k : ℕ) : ℝ) := by
        exact_mod_cast hden_insert_pos_nat
      have hden_pos :
          0 < ((sparseDenominator n I (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hden_pos_nat
      have hden_insert_cast :
          (((sparseDenominator n (insert j I) k : ℕ) : ℝ) + 1) =
            ((sparseDenominator n I (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hden_insert
      have hcalc :
          (1 - 1 / ((sparseDenominator n I (k + 1) : ℕ) : ℝ)) *
              (1 / ((sparseDenominator n (insert j I) k : ℕ) : ℝ)) =
            1 / ((sparseDenominator n I (k + 1) : ℕ) : ℝ) := by
        have hden_insert_ne :
            (((sparseDenominator n (insert j I) k : ℕ) : ℝ)) ≠ 0 :=
          ne_of_gt hden_insert_pos
        have hden_ne :
            (((sparseDenominator n I (k + 1) : ℕ) : ℝ)) ≠ 0 :=
          ne_of_gt hden_pos
        field_simp [hden_insert_cast, hden_insert_ne, hden_ne]
        linarith
      have hcoord_zero : (Pi.single j (1 : ℝ) : Fin n → ℝ) t = 0 := by
        rw [Pi.single_apply]
        simp [htj]
      rw [sparsePoint_apply_of_not_mem (n := n) I (k + 1) htI,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hcoord_zero,
        sparsePoint_apply_of_not_mem (n := n) (insert j I) k htInsert]
      simpa [one_div] using hcalc.symm

/-- When `I.card + 1 = n` and `j ∉ I`, the sparse point at stage one is the singleton at `j`. -/
private lemma sparsePoint_one_eq_single_of_boundary
    (I : Finset (Fin n))
    {j : Fin n}
    (hj : j ∉ I)
    (hboundary : I.card + 1 = n) :
    sparsePoint n I 1 =
      (Pi.single j (1 : ℝ)) := by
  have hInsert_eq_univ : insert j I = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [Fintype.card_fin, Finset.card_insert_of_notMem hj] using hboundary
  have hden_eq_one : sparseDenominator n I 1 = 1 := by
    dsimp [sparseDenominator]
    omega
  -- The boundary case leaves exactly the single fresh coordinate active.
  ext t
  by_cases htj : t = j
  · subst htj
    rw [sparsePoint_apply_of_not_mem (n := n) I 1 hj]
    simp [hden_eq_one]
  · have htI : t ∈ I := by
      have htInsert : t ∈ insert j I := by
        simp [hInsert_eq_univ]
      simpa [Finset.mem_insert, htj] using htInsert
    rw [sparsePoint_apply_of_mem (n := n) I 1 htI,
      Pi.single_apply]
    simp [htj]

/-- The sparse point at index `k` belongs to the `k`th positive-semidefinite Lovász–Schrijver
iterate of the half-sum cube when `I.card + k ≤ n` and `I.card < n`. -/
lemma sparsePoint_mem_iterate
    (I : Finset (Fin n))
    (k : ℕ)
    (hIk : I.card + k ≤ n)
    (hIlt : I.card < n) :
    sparsePoint n I k ∈
      (lovasz_schrijver_N_plus^[k]) (region n) := by
  classical
  induction k generalizing I with
  | zero =>
      -- Base case: the sparse point is already feasible for the original polytope.
      simpa using sparsePoint_zero_mem_region (n := n) I hIlt
  | succ k ih =>
      let Q : Set (Fin n → ℝ) := (lovasz_schrijver_N_plus^[k]) (region n)
      let x : Fin n → ℝ := sparsePoint n I (k + 1)
      have hcard_eq : (Finset.univ \ I).card = n - I.card := by
        simpa [Finset.compl_eq_univ_sdiff, Fintype.card_fin] using (Finset.card_compl I)
      have hcompl_pos : 0 < (Finset.univ \ I).card := by
        rw [hcard_eq]
        omega
      obtain ⟨j, hjmem⟩ := Finset.card_pos.mp hcompl_pos
      have hj : j ∉ I := (Finset.mem_sdiff.mp hjmem).2
      by_cases hboundary : I.card + 1 = n
      · have hk_zero : k = 0 := by
          omega
        have hx_eq : x = (Pi.single j (1 : ℝ)) := by
          simpa [x, hk_zero] using
            sparsePoint_one_eq_single_of_boundary
              (n := n) I hj hboundary
        -- At the boundary the successor point is a singleton indicator.
        simpa [x, hx_eq] using
          single_mem_iterate (n := n) j (k + 1)
      · have hinterior : I.card + 1 < n := by
          omega
        have hQconvex : Convex ℝ Q := by
          simpa [Q] using convex_iterate_region n k
        have hden_pos_nat :=
          sparseDenominator_pos (n := n) I (k + 1) hIk hIlt
        have hden_pos :
            0 < ((sparseDenominator n I (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hden_pos_nat
        let c : ℝ := 1 / ((sparseDenominator n I (k + 1) : ℕ) : ℝ)
        have hc_nonneg : 0 ≤ c := by
          dsimp [c]
          exact one_div_nonneg.mpr (le_of_lt hden_pos)
        have hden_ge_one :
            (1 : ℝ) ≤ ((sparseDenominator n I (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hden_pos_nat
        have hc_le_one : c ≤ 1 := by
          have hmul :=
            mul_le_mul_of_nonneg_right hden_ge_one
              (inv_nonneg.mpr (le_of_lt hden_pos))
          have hden_ne :
              ((sparseDenominator n I (k + 1) : ℕ) : ℝ) ≠ 0 :=
            ne_of_gt hden_pos
          dsimp [c] at *
          simpa [one_div, hden_ne, mul_assoc, mul_left_comm, mul_comm] using hmul
        have hone_sub_nonneg : 0 ≤ 1 - c := by
          linarith
        have hInsert_card : (insert j I).card + k ≤ n := by
          rw [Finset.card_insert_of_notMem hj]
          omega
        have hInsert_lt : (insert j I).card < n := by
          rw [Finset.card_insert_of_notMem hj]
          omega
        have hstep_j :
            x =
              c • (Pi.single j (1 : ℝ)) +
                (1 - c) • sparsePoint n (insert j I) k := by
          simpa [x, c] using
            sparsePoint_step (n := n) I k hIk hj
        have hcoord_j : (Pi.single j (1 : ℝ)) ∈ Q := by
          simpa [Q] using
            single_mem_iterate (n := n) j k
        have hinsert_mem : sparsePoint n (insert j I) k ∈ Q := by
          simpa [Q] using ih (I := insert j I) hInsert_card hInsert_lt
        have hx_mem : x ∈ Q := by
          -- The interior sparse point is a convex combination of two points already in `Q`.
          rw [hstep_j]
          exact hQconvex hcoord_j hinsert_mem hc_nonneg hone_sub_nonneg (by ring)
        have hx_nonneg : ∀ i : Fin n, 0 ≤ x i := by
          simpa [x] using sparsePoint_nonneg (n := n) I (k + 1) hIk hIlt
        have hx_sum_le_one : ∑ i : Fin n, x i ≤ 1 := by
          simpa [x] using
            sparsePoint_sum_le_one (n := n) I (k + 1) hIk hIlt
        have hcone0 : homogenized_point x ∈ homogenized_cone Q := by
          exact homogenized_point_mem_homogenized_cone Q (subset_convexHull ℝ Q hx_mem)
        rw [Function.iterate_succ_apply']
        rw [mem_lovasz_schrijver_N_plus_iff]
        refine ⟨singletonMomentMatrix x, ?_, ?_, ?_⟩
        · rw [isLovaszSchrijverMatrix_iff]
          refine ⟨singletonMomentMatrix_transpose x, ?_, ?_, ?_⟩
          · rw [singletonMomentMatrix_mulVec_single_zero]
            exact hcone0
          · intro i
            have hcoord_i : (Pi.single i (1 : ℝ)) ∈ Q := by
              simpa [Q] using
                single_mem_iterate (n := n) i k
            have hcone_coord_i :
                homogenized_point (Pi.single i (1 : ℝ)) ∈ homogenized_cone Q := by
              exact homogenized_point_mem_homogenized_cone Q
                (subset_convexHull ℝ Q hcoord_i)
            refine ⟨?_, ?_⟩
            · rw [singletonMomentMatrix_mulVec_single_succ]
              exact homogenizedCone_nonneg_smul_mem Q hcone_coord_i (hx_nonneg i)
            · by_cases hiI : i ∈ I
              · have hxi_zero : x i = 0 := by
                  simpa [x] using
                    sparsePoint_apply_of_mem (n := n) I (k + 1) hiI
                rw [singletonMomentMatrix_mulVec_single_sub, hxi_zero]
                simpa [hxi_zero] using hcone0
              · have hInsert_i_card : (insert i I).card + k ≤ n := by
                  rw [Finset.card_insert_of_notMem hiI]
                  omega
                have hInsert_i_lt : (insert i I).card < n := by
                  rw [Finset.card_insert_of_notMem hiI]
                  omega
                have hinsert_i_mem :
                    sparsePoint n (insert i I) k ∈ Q := by
                  simpa [Q] using ih (I := insert i I) hInsert_i_card hInsert_i_lt
                have hcone_insert_i :
                    homogenized_point (sparsePoint n (insert i I) k) ∈
                      homogenized_cone Q := by
                  exact homogenized_point_mem_homogenized_cone Q
                    (subset_convexHull ℝ Q hinsert_i_mem)
                have hxi_eq_c : x i = c := by
                  simpa [x, c] using
                    sparsePoint_apply_of_not_mem (n := n) I (k + 1) hiI
                have hstep_i :
                    x =
                      c • (Pi.single i (1 : ℝ)) +
                        (1 - c) • sparsePoint n (insert i I) k := by
                  simpa [x, c] using
                    sparsePoint_step (n := n) I k hIk hiI
                have hdiff_i :
                    homogenized_point x - x i •
                        homogenized_point (Pi.single i (1 : ℝ)) =
                      (1 - c) •
                        homogenized_point (sparsePoint n (insert i I) k) := by
                  rw [hxi_eq_c, hstep_i,
                    homogenizedPoint_affineCombination (by ring)]
                  ext m
                  simp [Pi.add_apply, Pi.smul_apply]
                rw [singletonMomentMatrix_mulVec_single_sub, hdiff_i]
                exact homogenizedCone_nonneg_smul_mem Q hcone_insert_i hone_sub_nonneg
          · intro i
            exact singletonMomentMatrix_diag_eq_firstColumn x i
        · exact singletonMomentMatrix_posSemidef hx_nonneg hx_sum_le_one
        · exact singletonMomentMatrix_mulVec_single_zero x

/-- Every point of the pure-integer hull of the half-sum cube has coordinate sum at least one. -/
lemma one_le_sum_of_mem_integerHull
    (n : ℕ)
    {x : Fin n → ℝ}
    (hx : x ∈ IntegerHull.hull (region n)) :
    1 ≤ ∑ i : Fin n, x i := by
  rw [IntegerHull.hull] at hx
  have hhalfspace :
      convexHull ℝ (IntegerHull.points (region n)) ⊆
        {y : Fin n → ℝ | 1 ≤ ∑ i : Fin n, y i} := by
    refine convexHull_min ?_ ?_
    · intro y hy
      rw [IntegerHull.mem_points_iff_forall] at hy
      rw [mem_region_iff] at hy
      rcases hy with ⟨hyP, hyInt⟩
      -- The sum is an integer and already lies above `1 / 2`, hence it is at least `1`.
      choose z hz using hyInt
      have hsum_int :
          ∃ t : ℤ, ∑ i : Fin n, y i = (t : ℝ) := by
        refine ⟨∑ i : Fin n, z i, ?_⟩
        calc
          ∑ i : Fin n, y i = ∑ i : Fin n, ((z i : ℤ) : ℝ) := by simp [hz]
          _ = ((∑ i : Fin n, z i : ℤ) : ℝ) := by simp
      rcases hsum_int with ⟨t, ht⟩
      have ht_ge_one : (1 : ℤ) ≤ t := by
        have ht_half : (1 / 2 : ℝ) ≤ (t : ℝ) := by simpa [ht] using hyP.2
        by_contra ht_lt_one
        have ht_le_zero : t ≤ 0 := by omega
        have ht_le_zero_real : (t : ℝ) ≤ 0 := by
          exact_mod_cast ht_le_zero
        linarith
      have ht_ge_one_real : (1 : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast ht_ge_one
      simpa [ht] using ht_ge_one_real
    · intro y hy z hz a b ha hb hab
      -- The halfspace `{y | 1 ≤ ∑ i, y i}` is convex.
      dsimp at hy hz ⊢
      have hcomb : 1 ≤ a * ∑ i : Fin n, y i + b * ∑ i : Fin n, z i := by
        nlinarith
      simpa [Pi.smul_apply, Pi.add_apply, Finset.mul_sum, Finset.sum_add_distrib] using hcomb
  exact hhalfspace hx

/-- The uniform point has coordinate sum strictly less than one when `k < n`. -/
private lemma uniformPoint_sum_lt_one
    (n k : ℕ)
    (hk : k < n) :
    ∑ i : Fin n, uniformPoint n k i < 1 := by
  have hden_pos_nat : 0 < 2 * n - k := by omega
  have hden_pos : 0 < ((2 * n - k : ℕ) : ℝ) := by
    exact_mod_cast hden_pos_nat
  have hnum_lt_den : (n : ℝ) < ((2 * n - k : ℕ) : ℝ) := by
    exact_mod_cast (show n < 2 * n - k by omega)
  calc
    ∑ i : Fin n, uniformPoint n k i
        = (n : ℝ) / ((2 * n - k : ℕ) : ℝ) := by
            simp [uniformPoint, Finset.sum_const, Fintype.card_fin,
              div_eq_mul_inv, mul_comm]
    _ < 1 := by
      refine (div_lt_iff₀ hden_pos).2 ?_
      simpa using hnum_lt_den

/-- For `0 < n` and `k ≤ n`, the constant vector with coordinate `1 / (2 * n - k)`
belongs to the `k`th positive-semidefinite Lovász–Schrijver iterate of the half-sum cube. -/
theorem uniformPoint_mem_iterate
    (n k : ℕ)
    (hn : 0 < n)
    (hk : k ≤ n) :
    uniformPoint n k ∈
      (lovasz_schrijver_N_plus^[k]) (region n) := by
  -- The textbook point is the empty-support specialization of the sparse induction.
  have heq : sparsePoint n ∅ k = uniformPoint n k := by
    funext j
    simp [uniformPoint, sparsePoint, sparseDenominator]
  rw [← heq]
  exact
    sparsePoint_mem_iterate
      (n := n) (I := ∅) k (by simpa using hk) (by simpa using hn)

/-- For `k < n`, the `k`th positive-semidefinite Lovász–Schrijver iterate of the half-sum
cube differs from its pure-integer hull. -/
theorem iterate_ne_integerHull
    (n k : ℕ)
    (hk : k < n) :
    (lovasz_schrijver_N_plus^[k]) (region n) ≠
      IntegerHull.hull (region n) := by
  intro hEq
  have hn : 0 < n := by omega
  let x := uniformPoint n k
  have hx_iter :
      x ∈ (lovasz_schrijver_N_plus^[k]) (region n) :=
    uniformPoint_mem_iterate n k hn (Nat.le_of_lt hk)
  have hx_hull : x ∈ IntegerHull.hull (region n) := by
    simpa [x] using hEq ▸ hx_iter
  have hsum_ge : 1 ≤ ∑ i : Fin n, x i :=
    one_le_sum_of_mem_integerHull n hx_hull
  have hsum_lt : ∑ i : Fin n, x i < 1 :=
    uniformPoint_sum_lt_one n k hk
  linarith

/-- The positive-semidefinite Lovász–Schrijver rank of the half-sum cube in dimension `n`
is at least `n` whenever the rank exists. -/
theorem le_rank
    {n t : ℕ}
    (ht : IterationRank.IsPolyhedronRank
      lovasz_schrijver_N_plus
      (region n) t) :
    n ≤ t := by
  by_contra hnt
  exact iterate_ne_integerHull n t
    (Nat.lt_of_not_ge hnt) ht.eq_integer_hull

end ReasLib.Optimization.IntegerProgramming.HalfSumCube
