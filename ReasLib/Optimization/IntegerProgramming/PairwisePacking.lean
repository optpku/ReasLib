/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Log
public import ReasLib.Optimization.IntegerProgramming.ChvatalClosure
public import ReasLib.Optimization.IntegerProgramming.IterationRank

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Combinatorics.BoundedSubsetPacking

/-! Pairwise packing polyhedra and the threshold subset-sum description of their
pure-integer Chvátal closure iterates. -/

open scoped BigOperators Matrix

public section

namespace PairwisePacking

variable {n : ℕ}

/-- The nonnegative pairwise packing polyhedron
`P = {x ∈ ℝ_+^n | x_i + x_j ≤ 1 for all 1 ≤ i < j ≤ n}`. -/
@[expose] def polyhedron (n : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin n, 0 ≤ x i) ∧
      ∀ ⦃i j : Fin n⦄, i < j → x i + x j ≤ 1}

/-- Membership in `polyhedron n` is exactly nonnegativity together with the
pairwise inequalities `x_i + x_j ≤ 1` for `i < j`. -/
theorem mem_polyhedron_iff
    {x : Fin n → ℝ} :
    x ∈ polyhedron n ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ ⦃i j : Fin n⦄, i < j → x i + x j ≤ 1 :=
  Iff.rfl

/-- `PairwisePacking.polyhedron` satisfies the pairwise
inequality `x i + x j ≤ 1` for any two distinct indices. -/
lemma pairwise_bound_of_ne
    {x : Fin n → ℝ}
    (hx : x ∈ PairwisePacking.polyhedron n)
    {i j : Fin n}
    (hij : i ≠ j) :
    x i + x j ≤ 1 := by
  -- Reorder the pair into the increasing order used by the packing inequalities.
  rw [PairwisePacking.mem_polyhedron_iff] at hx
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hx.2 hij_lt
  · simpa [add_comm] using hx.2 hji_lt

/-- The pairwise packing polyhedron has a finite real matrix presentation. -/
lemma is_polyhedron_polyhedron
    (n : ℕ) :
    is_polyhedron (PairwisePacking.polyhedron n) := by
  let nonnegMatrix : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i ↦ -Pi.single i (1 : ℝ)
  let pairMatrix : Matrix (Fin (n * n)) (Fin n) ℝ :=
    Matrix.of fun p ↦
      if p.divNat < p.modNat then
        fun k ↦ (if k = p.divNat then (1 : ℝ) else 0) + if k = p.modNat then (1 : ℝ) else 0
      else
        0
  let pairRhs : Fin (n * n) → ℝ :=
    fun p ↦ if p.divNat < p.modNat then 1 else 0
  -- Present the pairwise system by stacking the nonnegativity rows with all ordered pair rows.
  refine (is_polyhedron_iff).2
    ⟨n + n * n, Matrix.of (Fin.append (fun i j ↦ nonnegMatrix i j) (fun i j ↦ pairMatrix i j)),
      Fin.append 0 pairRhs, ?_⟩
  ext x
  have hsingle_row (i : Fin n) :
      ∑ k, ((Pi.single i (1 : ℝ) : Fin n → ℝ) k) * x k = x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hi
      exact (hi (by simp)).elim
  have hpair_row (p : Fin (n * n)) :
      ∑ k, ((if k = p.divNat then (1 : ℝ) else 0) + if k = p.modNat then (1 : ℝ) else 0) * x k =
        x p.divNat + x p.modNat := by
    calc
      ∑ k, ((if k = p.divNat then (1 : ℝ) else 0) + if k = p.modNat then (1 : ℝ) else 0) * x k
          = ∑ k,
              ((if k = p.divNat then (1 : ℝ) else 0) * x k +
                (if k = p.modNat then (1 : ℝ) else 0) * x k) := by
                refine Finset.sum_congr rfl ?_
                intro k _
                ring
      _ = (∑ k, (if k = p.divNat then (1 : ℝ) else 0) * x k) +
            ∑ k, (if k = p.modNat then (1 : ℝ) else 0) * x k := by
              rw [Finset.sum_add_distrib]
      _ = x p.divNat + x p.modNat := by
            simp
  constructor
  · intro hx
    rw [PairwisePacking.mem_polyhedron_iff] at hx
    rw [mem_primal_feasible_region_iff]
    intro r
    refine Fin.addCases ?_ ?_ r
    · intro i
      -- The first block is exactly the coordinatewise nonnegativity system `-x_i ≤ 0`.
      simpa [nonnegMatrix, Matrix.mulVec, dotProduct, hsingle_row i] using hx.1 i
    · intro p
      -- The second block keeps the rows corresponding to `i < j` and zeros out the rest.
      by_cases hij : p.divNat < p.modNat
      · simpa [pairMatrix, pairRhs, hij, Matrix.mulVec, dotProduct, hpair_row p] using hx.2 hij
      · simp [pairMatrix, pairRhs, hij, Matrix.mulVec, dotProduct]
  · intro hx
    rw [mem_primal_feasible_region_iff] at hx
    rw [PairwisePacking.mem_polyhedron_iff]
    refine ⟨?_, ?_⟩
    · intro i
      simpa [nonnegMatrix, Matrix.mulVec, dotProduct, hsingle_row i] using
        hx (Fin.castAdd (n * n) i)
    · intro i j hij
      have hdiv :
          (finProdFinEquiv (i, j)).divNat = i := congrArg Prod.fst (finProdFinEquiv.left_inv (i, j))
      have hmod :
          (finProdFinEquiv (i, j)).modNat = j := congrArg Prod.snd (finProdFinEquiv.left_inv (i, j))
      have hij' : (finProdFinEquiv (i, j)).divNat < (finProdFinEquiv (i, j)).modNat := by
        simpa [hdiv, hmod] using hij
      have hrow := hx (Fin.natAdd n (finProdFinEquiv (i, j)))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.append_right, pairMatrix, pairRhs,
        ite_eq_left hij', hpair_row] at hrow
      simpa only [hdiv, hmod] using hrow

/-- The nonnegative polyhedron cut out by the subset-sum inequalities
`∑_{j ∈ J} x_j ≤ 1` for all `(k + 2)`-element subsets `J`. -/
@[expose] def subsetSumRelaxation
    (n k : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin n, 0 ≤ x i) ∧
      ∀ J : Finset (Fin n), J.card = k + 2 → J.sum x ≤ 1}

/-- Membership in `subsetSumRelaxation n k` is exactly nonnegativity together
with the subset-sum inequalities `∑_{j ∈ J} x_j ≤ 1` for all `(k + 2)`-element sets `J`. -/
theorem mem_subsetSumRelaxation_iff
    {k : ℕ}
    {x : Fin n → ℝ} :
    x ∈ subsetSumRelaxation n k ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ J : Finset (Fin n), J.card = k + 2 → J.sum x ≤ 1 :=
  Iff.rfl

/-- The threshold subset-sum relaxation at stage `t` has nonnegative coordinates and
bounds the sum over every subset of size `min(n, 2^t + 1)` by one. -/
@[expose] def stage (n t : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (∀ i : Fin n, 0 ≤ x i) ∧
      ∀ I : Finset (Fin n),
        I.card = Nat.min n (2 ^ t + 1) → I.sum x ≤ 1}

/-- Membership in `stage n t` is exactly nonnegativity together
with the threshold subset-sum bounds `∑_{i ∈ I} x_i ≤ 1` for all subsets of cardinality
`min(n, 2^t + 1)`. -/
theorem mem_stage_iff
    {t : ℕ}
    {x : Fin n → ℝ} :
    x ∈ stage n t ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ I : Finset (Fin n),
          I.card = Nat.min n (2 ^ t + 1) → I.sum x ≤ 1 :=
  Iff.rfl

/-- A point in the `t`-th subset-sum relaxation satisfies every
subset-sum inequality whose support has cardinality at most the active threshold. -/
lemma sum_le_one_of_card_le
    {t : ℕ}
    {x : Fin n → ℝ}
    (hx : x ∈ stage n t)
    {J : Finset (Fin n)}
    (hJ : J.card ≤ Nat.min n (2 ^ t + 1)) :
    J.sum x ≤ 1 := by
  rw [mem_stage_iff] at hx
  let m := Nat.min n (2 ^ t + 1)
  obtain ⟨K, hJK, hKcard⟩ :=
    Finset.exists_superset_card_eq (s := J) (n := m) hJ (by
      simp [m])
  -- Enlarge `J` to an active set `K`, then use nonnegativity to compare the two sums.
  have hJ_le_K : J.sum x ≤ K.sum x := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hJK ?_
    intro i hiK hiJ'
    exact hx.1 i
  have hK_le : K.sum x ≤ 1 := hx.2 K hKcard
  exact hJ_le_K.trans hK_le

/-- When `n ≥ 2`, the pairwise packing polyhedron is the stage-`0`
subset-sum relaxation. -/
lemma polyhedron_eq_stage_zero
    (hn : 2 ≤ n) :
    polyhedron n = stage n 0 := by
  ext x
  rw [mem_polyhedron_iff, mem_stage_iff]
  have hmin : Nat.min n (2 ^ 0 + 1) = 2 := by
    simpa using (Nat.min_eq_right hn : Nat.min n 2 = 2)
  constructor
  · rintro ⟨hx_nonneg, hx_pair⟩
    refine ⟨hx_nonneg, ?_⟩
    intro I hI
    rw [hmin] at hI
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hI
    -- Rewrite the two-element subset inequality as a pairwise inequality.
    have hsum :
        ({i, j} : Finset (Fin n)).sum x = x i + x j := by
      rw [Finset.sum_insert]
      · simp
      · simp [hij]
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · rw [hsum]
      exact hx_pair hij_lt
    · rw [hsum, add_comm]
      exact hx_pair hji_lt
  · rintro ⟨hx_nonneg, hx_subset⟩
    refine ⟨hx_nonneg, ?_⟩
    intro i j hij
    have hcard_pair : ({i, j} : Finset (Fin n)).card = 2 := by
      exact Finset.card_pair hij.ne
    have hpair :
        ({i, j} : Finset (Fin n)).sum x ≤ 1 := by
      apply hx_subset
      rw [hmin]
      exact hcard_pair
    have hsum :
        ({i, j} : Finset (Fin n)).sum x = x i + x j := by
      rw [Finset.sum_insert]
      · simp
      · simp [hij.ne]
    -- Specialize the stage-`0` subset inequality to the pair `{i, j}`.
    rw [hsum] at hpair
    exact hpair

/-- The zero vector belongs to every threshold subset-sum relaxation. -/
lemma zero_mem_stage
    (n t : ℕ) :
    (0 : Fin n → ℝ) ∈ stage n t := by
  -- Every active subset sum of the zero vector is exactly `0`.
  rw [mem_stage_iff]
  simp

/-- Every unit vector belongs to every threshold subset-sum relaxation,
because every active subset sum is at most the full unit-vector sum `1`. -/
lemma single_mem_stage
    (n t : ℕ)
    (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ stage n t := by
  rw [mem_stage_iff]
  refine ⟨?_, ?_⟩
  · -- Unit vectors are coordinatewise nonnegative.
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
  · intro I hI
    -- Compare the subset sum with the full sum of the same unit vector.
    have hsubset :
        I.sum (Pi.single i (1 : ℝ)) ≤
          (Finset.univ : Finset (Fin n)).sum (Pi.single i (1 : ℝ)) := by
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ by
        by_cases hji : j = i
        · subst hji
          simp
        · simp [Pi.single_eq_of_ne hji]
    simpa using hsubset

/-- Every point of the simplex
`{x ≥ 0 | ∑ i, x i ≤ 1}` already lies in every threshold subset-sum relaxation. -/
lemma mem_stage_of_sum_le_one
    {t : ℕ}
    {x : Fin n → ℝ}
    (hx_nonneg : ∀ i : Fin n, 0 ≤ x i)
    (hx_sum : ∑ i : Fin n, x i ≤ 1) :
    x ∈ stage n t := by
  rw [mem_stage_iff]
  refine ⟨hx_nonneg, ?_⟩
  intro I hI
  -- Every active subset sum is bounded by the full nonnegative sum.
  exact (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hx_nonneg i).trans hx_sum

/-- Once the active threshold reaches `n`, the stage is exactly the
standard simplex `{x ≥ 0 | ∑ i, x i ≤ 1}`. -/
lemma stage_eq_simplex_of_saturated
    {s : ℕ}
    (hsat : Nat.min n (2 ^ s + 1) = n) :
    stage n s =
      {x : Fin n → ℝ | (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i ≤ 1} := by
  ext x
  rw [mem_stage_iff]
  constructor
  · rintro ⟨hx_nonneg, hx_subset⟩
    refine ⟨hx_nonneg, ?_⟩
    -- The unique active subset of size `n` is `Finset.univ`.
    simpa [hsat] using hx_subset Finset.univ (by simp [hsat])
  · rintro ⟨hx_nonneg, hx_sum⟩
    exact mem_stage_of_sum_le_one
      (n := n) (t := s) hx_nonneg hx_sum

/-- Every simplex point survives one pure-integer Chvátal step from any
threshold subset-sum stage. -/
lemma mem_closure_stage_of_sum_le_one
    {s : ℕ}
    {x : Fin n → ℝ}
    (hx_nonneg : ∀ i : Fin n, 0 ≤ x i)
    (hx_sum : ∑ i : Fin n, x i ≤ 1) :
    x ∈ ChvatalClosure.pureInteger (stage n s) := by
  rw [ChvatalClosure.mem_pureInteger_iff]
  refine ⟨mem_stage_of_sum_le_one
    (n := n) (t := s) hx_nonneg hx_sum, ?_⟩
  intro c d hvalid
  rw [is_valid_inequality_iff] at hvalid
  have hd_nonneg : 0 ≤ d := by
    -- Testing the valid inequality at the zero vector forces a nonnegative right-hand side.
    simpa using hvalid (zero_mem_stage n s)
  have hfloor_nonneg_int : 0 ≤ Int.floor d :=
    Int.floor_nonneg.mpr hd_nonneg
  have hfloor_nonneg : 0 ≤ (((Int.floor d : ℤ) : ℝ)) := by
    exact_mod_cast hfloor_nonneg_int
  have hcoord_floor : ∀ i : Fin n, (c i : ℝ) ≤ (((Int.floor d : ℤ) : ℝ)) := by
    intro i
    have hsingle_valid :
        (fun j ↦ (c j : ℝ)) ⬝ᵥ Pi.single i (1 : ℝ) ≤ d := by
      exact hvalid (single_mem_stage n s i)
    have hci_le_d : (c i : ℝ) ≤ d := by
      -- Evaluating the cut on `e_i` reads off the `i`th coefficient directly.
      simpa [dotProduct, Pi.single_apply] using hsingle_valid
    have hci_floor_int : c i ≤ Int.floor d :=
      Int.le_floor.mpr hci_le_d
    exact_mod_cast hci_floor_int
  have hdot_le :
      (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤
        ∑ i : Fin n, (((Int.floor d : ℤ) : ℝ)) * x i := by
    -- Bound each coefficient by the common floor bound and sum the coordinatewise inequalities.
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hcoord_floor i) (hx_nonneg i)
  calc
    (fun i ↦ (c i : ℝ)) ⬝ᵥ x
        ≤ ∑ i : Fin n, (((Int.floor d : ℤ) : ℝ)) * x i := hdot_le
    _ = (((Int.floor d : ℤ) : ℝ)) * ∑ i : Fin n, x i := by
          rw [← Finset.mul_sum]
    _ ≤ (((Int.floor d : ℤ) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hx_sum hfloor_nonneg
    _ = ((Int.floor d : ℤ) : ℝ) := by
          simp

/-- Once a stage has saturated to the simplex, one more pure-integer
Chvátal step leaves it unchanged. -/
private lemma closure_stage_of_saturated
    {s : ℕ}
    (hsat : Nat.min n (2 ^ s + 1) = n) :
    ChvatalClosure.pureInteger (stage n s) =
      stage n (s + 1) := by
  have hs_le : n ≤ 2 ^ s + 1 := by
    rw [← hsat]
    exact Nat.min_le_right n (2 ^ s + 1)
  have hpow_le : 2 ^ s + 1 ≤ 2 ^ (s + 1) + 1 := by
    have hpow : 2 ^ s ≤ 2 ^ (s + 1) := by
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ s)
    omega
  have hnext :
      Nat.min n (2 ^ (s + 1) + 1) = n := by
    exact Nat.min_eq_left (hs_le.trans hpow_le)
  ext x
  constructor
  · intro hx
    have hx_base : x ∈ stage n s :=
      (ChvatalClosure.mem_pureInteger_iff.mp hx).1
    -- The ambient membership already puts the point in the simplex, which is the next stage too.
    rw [stage_eq_simplex_of_saturated
      (n := n) (s := s) hsat] at hx_base
    rw [stage_eq_simplex_of_saturated
      (n := n) (s := s + 1) hnext]
    exact hx_base
  · intro hx
    rw [stage_eq_simplex_of_saturated
      (n := n) (s := s + 1) hnext] at hx
    -- Every simplex point already survives the preceding closure step.
    exact mem_closure_stage_of_sum_le_one
      (n := n) (s := s) hx.1 hx.2

/-- Every threshold subset-sum stage is down-closed under
coordinatewise decrease. -/
lemma mem_stage_of_nonneg_of_le
    {t : ℕ}
    {x y : Fin n → ℝ}
    (hx : x ∈ stage n t)
    (hy_nonneg : ∀ i : Fin n, 0 ≤ y i)
    (hy_le : ∀ i : Fin n, y i ≤ x i) :
    y ∈ stage n t := by
  rw [mem_stage_iff] at hx ⊢
  refine ⟨hy_nonneg, ?_⟩
  intro I hI
  -- Compare the new subset sum coordinatewise against the old feasible point.
  exact (Finset.sum_le_sum fun i _ ↦ hy_le i).trans (hx.2 I hI)

/-- Truncating an integer coefficient vector to its positive part
preserves validity on the down-closed threshold subset-sum stages. -/
private lemma valid_positivePart_on_stage
    {s : ℕ}
    {c : Fin n → ℤ}
    {d : ℝ}
    (hvalid :
      is_valid_inequality
        (stage n s)
        (fun i ↦ (c i : ℝ)) d) :
    is_valid_inequality
      (stage n s)
      (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) d := by
  rw [is_valid_inequality_iff] at hvalid ⊢
  intro x hx
  let y : Fin n → ℝ := fun i ↦ if 0 ≤ c i then x i else 0
  have hy_mem :
      y ∈ stage n s := by
    -- Zeroing the negative-coefficient coordinates only decreases the point.
    refine mem_stage_of_nonneg_of_le (n := n) (t := s) hx ?_ ?_
    · intro i
      by_cases hci : 0 ≤ c i
      · simpa [y, hci] using (show 0 ≤ x i from
          (mem_stage_iff.mp hx).1 i)
      · simp [y, hci]
    · intro i
      by_cases hci : 0 ≤ c i
      · simp [y, hci]
      · have hx_nonneg : 0 ≤ x i :=
          (mem_stage_iff.mp hx).1 i
        simp [y, hci, hx_nonneg]
  have hy_valid :
      (fun i ↦ (c i : ℝ)) ⬝ᵥ y ≤ d :=
    hvalid hy_mem
  have hdot :
      (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) ⬝ᵥ x =
        (fun i ↦ (c i : ℝ)) ⬝ᵥ y := by
    -- The positive part agrees with `c` on the kept coordinates and vanishes elsewhere.
    unfold dotProduct y
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hci : 0 ≤ c i
    · simp [hci]
    · have hci_le : c i ≤ 0 := le_of_not_ge hci
      simp [hci, max_eq_right hci_le]
  rw [hdot]
  exact hy_valid

/-- When the active threshold is `m`, the constant vector `1 / m`
lies in the same threshold subset-sum relaxation. -/
lemma const_inv_mem_stage
    {s m : ℕ}
    (hm : Nat.min n (2 ^ s + 1) = m)
    (hm_pos : 0 < m) :
    (fun _ : Fin n ↦ (1 : ℝ) / (m : ℝ)) ∈
      stage n s := by
  rw [mem_stage_iff]
  refine ⟨?_, ?_⟩
  · -- The constant witness is coordinatewise nonnegative.
    intro i
    exact one_div_nonneg.mpr (show 0 ≤ (m : ℝ) by positivity)
  · intro I hI
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hm_pos)
    have hIm : I.card = m := by
      simpa [hm] using hI
    have hIm_real : (I.card : ℝ) = m := by
      exact_mod_cast hIm
    -- Every active subset sum of the constant witness is exactly `1`.
    calc
      I.sum (fun _ : Fin n ↦ (1 : ℝ) / (m : ℝ))
          = (I.card : ℝ) * ((m : ℝ)⁻¹) := by
              simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ = (m : ℝ) * ((m : ℝ)⁻¹) := by rw [hIm_real]
      _ = 1 := by rw [mul_inv_cancel₀ hm_ne]
      _ ≤ 1 := by simp

/-- When the stage-`s` threshold is below the dimension, averaging the stage-`s` inequalities
on a next-stage support bounds its sum by its cardinality divided by that threshold. -/
private lemma next_stage_sum_le_average_bound
    {s : ℕ}
    {J : Finset (Fin n)}
    {y : Fin n → ℝ}
    (hsat : Nat.min n (2 ^ s + 1) ≠ n)
    (hy : y ∈ stage n s)
    (hJ : J.card = Nat.min n (2 ^ (s + 1) + 1)) :
    J.sum y ≤ (J.card : ℝ) / (Nat.min n (2 ^ s + 1) : ℝ) := by
  classical
  let m := Nat.min n (2 ^ s + 1)
  have hpow_lt_n : 2 ^ s + 1 < n := by
    by_contra hnot
    exact hsat (Nat.min_eq_left (by omega))
  have hm_eq : m = 2 ^ s + 1 := Nat.min_eq_right (le_of_lt hpow_lt_n)
  have hm_pos : 0 < m := by
    rw [hm_eq]
    positivity
  have hm_le_J : m ≤ J.card := by
    rw [hJ, hm_eq]
    exact le_min (le_of_lt hpow_lt_n) (by omega)
  let c := Nat.choose (J.card - 1) (m - 1)
  have hdoubleCount :
      ∑ I ∈ J.powersetCard m, I.sum y = (c : ℝ) * J.sum y := by
    -- Exchange the subset and coordinate sums, then count the active subsets containing a point.
    calc
      ∑ I ∈ J.powersetCard m, I.sum y =
          ∑ I ∈ J.powersetCard m, ∑ i ∈ J, if i ∈ I then y i else 0 := by
            refine Finset.sum_congr rfl ?_
            intro I hI
            have hIJ : I ⊆ J := (Finset.mem_powersetCard.mp hI).1
            symm
            refine (Finset.sum_ite_mem (s := J) (t := I) (f := y)).trans ?_
            simp [Finset.inter_eq_right.mpr hIJ]
      _ = ∑ i ∈ J, ∑ I ∈ J.powersetCard m, if i ∈ I then y i else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ i ∈ J, (c : ℝ) * y i := by
            refine Finset.sum_congr rfl ?_
            intro i hiJ
            have hcount :
                ((J.powersetCard m).filter fun I ↦ i ∈ I).card = c := by
              simpa only [Finset.singleton_subset_iff, Finset.card_singleton] using
                Finset.card_filter_powersetCard_subset ({i} : Finset (Fin n)) J m
                  (by simp [hiJ]) hm_pos
            calc
              (∑ I ∈ J.powersetCard m, if i ∈ I then y i else 0) =
                  (∑ I ∈ J.powersetCard m, (if i ∈ I then (1 : ℝ) else 0) * y i) := by
                    refine Finset.sum_congr rfl ?_
                    intro I hI
                    by_cases hiI : i ∈ I <;> simp [hiI]
              _ = (∑ I ∈ J.powersetCard m, if i ∈ I then (1 : ℝ) else 0) * y i := by
                    rw [Finset.sum_mul]
              _ = (c : ℝ) * y i := by
                    congr 1
                    rw [Finset.sum_boole]
                    exact_mod_cast hcount
      _ = (c : ℝ) * J.sum y := by
            rw [Finset.mul_sum]
  have hsumSubsets :
      ∑ I ∈ J.powersetCard m, I.sum y ≤
        ∑ I ∈ J.powersetCard m, (1 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro I hI
    exact (mem_stage_iff.mp hy).2 I
      (by simpa [m] using (Finset.mem_powersetCard.mp hI).2)
  have hscaled :
      (c : ℝ) * J.sum y ≤ (Nat.choose J.card m : ℝ) := by
    calc
      (c : ℝ) * J.sum y = ∑ I ∈ J.powersetCard m, I.sum y := hdoubleCount.symm
      _ ≤ ∑ I ∈ J.powersetCard m, (1 : ℝ) := hsumSubsets
      _ = (Nat.choose J.card m : ℝ) := by simp
  have hJ_pos : 0 < J.card := lt_of_lt_of_le hm_pos hm_le_J
  have hchooseIdentity :
      J.card * c = Nat.choose J.card m * m := by
    simpa [c, Nat.sub_add_cancel hJ_pos, Nat.sub_add_cancel hm_pos] using
      Nat.add_one_mul_choose_eq (J.card - 1) (m - 1)
  have hc_pos_nat : 0 < c := by
    exact Nat.choose_pos (by omega)
  have hc_pos : 0 < (c : ℝ) := by
    exact_mod_cast hc_pos_nat
  have hm_pos_real : 0 < (m : ℝ) := by
    exact_mod_cast hm_pos
  -- Multiply by the positive incidence count, use the binomial identity, and cancel it.
  apply (le_div_iff₀ hm_pos_real).2
  apply (mul_le_mul_iff_left₀ hc_pos).mp
  calc
    (J.sum y * (m : ℝ)) * (c : ℝ) = ((c : ℝ) * J.sum y) * (m : ℝ) := by ring
    _ ≤ (Nat.choose J.card m : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hscaled hm_pos_real.le
    _ = (J.card : ℝ) * (c : ℝ) := by exact_mod_cast hchooseIdentity.symm

/-- If `m > 0` and `m ≤ |J| < 2m`, the floor of `|J| / m` is one. -/
private lemma floor_div_card_eq_one
    {J : Finset (Fin n)}
    {m : ℕ}
    (hm_pos : 0 < m)
    (hm_le : m ≤ J.card)
    (hJ_lt : J.card < 2 * m) :
    Int.floor ((J.card : ℝ) / (m : ℝ)) = 1 := by
  have hm_pos_real : 0 < (m : ℝ) := by
    exact_mod_cast hm_pos
  -- Put the quotient into the interval `[1, 2)`, which is the defining window for floor `1`.
  apply Int.floor_eq_iff.mpr
  constructor
  · have hJ_ge_real : (m : ℝ) ≤ J.card := by
      exact_mod_cast hm_le
    exact (le_div_iff₀ hm_pos_real).2 (by simpa using hJ_ge_real)
  · have hdiv_lt : (J.card : ℝ) / (m : ℝ) < (1 : ℝ) + 1 := by
      exact (div_lt_iff₀ hm_pos_real).2 (by exact_mod_cast hJ_lt)
    simpa using hdiv_lt

/-- When the current threshold is below the dimension, a valid nonnegative integer cut
with right-hand side `d` has each coefficient at most `⌊d⌋₊` and total demand at most
`⌊d⌋₊` times the next-stage threshold. -/
private lemma nat_valid_bounds_of_unsaturated
    {s : ℕ}
    {a : Fin n → ℕ}
    {d : ℝ}
    (hsat : Nat.min n (2 ^ s + 1) ≠ n)
    (hvalid :
      is_valid_inequality
        (stage n s)
        (fun i ↦ (a i : ℝ)) d) :
    let k := Int.toNat (Int.floor d)
    (∀ i : Fin n, a i ≤ k) ∧
      ∑ i : Fin n, a i ≤ k * Nat.min n (2 ^ (s + 1) + 1) := by
  let m := Nat.min n (2 ^ s + 1)
  let k := Int.toNat (Int.floor d)
  rw [is_valid_inequality_iff] at hvalid
  change (∀ i : Fin n, a i ≤ k) ∧
    ∑ i : Fin n, a i ≤ k * Nat.min n (2 ^ (s + 1) + 1)
  have hpow_lt_n : 2 ^ s + 1 < n := by
    by_contra hnot
    exact hsat (Nat.min_eq_left (by omega))
  have hm_eq : m = 2 ^ s + 1 := Nat.min_eq_right (le_of_lt hpow_lt_n)
  have hm_pos : 0 < m := by
    rw [hm_eq]
    positivity
  have hd_nonneg : 0 ≤ d := by
    -- Validity at the zero vector fixes the sign needed to identify `k` with the floor.
    simpa using hvalid (zero_mem_stage n s)
  have hfloor_nonneg : 0 ≤ Int.floor d := Int.floor_nonneg.mpr hd_nonneg
  have hk_int : (k : ℤ) = Int.floor d := by
    exact Int.toNat_of_nonneg hfloor_nonneg
  have hk_real : (k : ℝ) = ((Int.floor d : ℤ) : ℝ) := by
    exact_mod_cast hk_int
  have ha_bound : ∀ i : Fin n, a i ≤ k := by
    intro i
    have hsingle :
        (fun j ↦ (a j : ℝ)) ⬝ᵥ Pi.single i (1 : ℝ) ≤ d :=
      hvalid (single_mem_stage n s i)
    have hai_le_d : (a i : ℝ) ≤ d := by
      simpa [dotProduct, Pi.single_apply] using hsingle
    have hai_floor : (a i : ℤ) ≤ Int.floor d := Int.le_floor.mpr hai_le_d
    exact_mod_cast hai_floor.trans_eq hk_int.symm
  have hwitness := hvalid
    (const_inv_mem_stage
      (n := n) (s := s) (m := m) rfl hm_pos)
  have hratio :
      ((∑ i : Fin n, a i : ℕ) : ℝ) / (m : ℝ) ≤ d := by
    simpa [dotProduct, div_eq_mul_inv, ← Finset.sum_mul] using hwitness
  have hd_lt : d < (k : ℝ) + 1 := by
    calc
      d < ((Int.floor d : ℤ) : ℝ) + 1 := Int.lt_floor_add_one d
      _ = (k : ℝ) + 1 := by rw [hk_real]
  have hm_pos_real : 0 < (m : ℝ) := by
    exact_mod_cast hm_pos
  have hsum_lt_real :
      ((∑ i : Fin n, a i : ℕ) : ℝ) < (m : ℝ) * ((k : ℝ) + 1) := by
    simpa [mul_comm] using (div_lt_iff₀ hm_pos_real).mp (hratio.trans_lt hd_lt)
  have hsum_lt : ∑ i : Fin n, a i < m * (k + 1) := by
    exact_mod_cast hsum_lt_real
  refine ⟨ha_bound, ?_⟩
  by_cases hn_next : n ≤ 2 ^ (s + 1) + 1
  · -- If the next threshold is `n`, sum the coordinatewise floor bounds.
    calc
      ∑ i : Fin n, a i ≤ ∑ _i : Fin n, k :=
        Finset.sum_le_sum fun i _ ↦ ha_bound i
      _ = n * k := by simp
      _ = k * n := Nat.mul_comm n k
      _ = k * Nat.min n (2 ^ (s + 1) + 1) := by
        exact congrArg (fun u ↦ k * u) (Nat.min_eq_left hn_next).symm
  · have hnext_eq : 2 ^ (s + 1) + 1 = 2 * m - 1 := by
      rw [hm_eq, pow_succ]
      omega
    have hthreshold : Nat.min n (2 ^ (s + 1) + 1) = 2 * m - 1 :=
      (Nat.min_eq_right (le_of_not_ge hn_next)).trans hnext_eq
    apply le_of_le_of_eq ?_ (congrArg (fun u ↦ k * u) hthreshold.symm)
    by_cases hk_zero : k = 0
    · have ha_zero : ∀ i : Fin n, a i = 0 := by
        intro i
        specialize ha_bound i
        omega
      simp [hk_zero, ha_zero]
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_zero
      -- The strict constant-witness bound fits below `k(2m-1)` as soon as `k ≥ 1`.
      have hk_decomp : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      have hm_decomp : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      have htwo_m_pos : 0 < 2 * m := Nat.mul_pos (by decide) hm_pos
      have htwo_m_decomp : 2 * m = (2 * m - 1) + 1 :=
        (Nat.sub_add_cancel htwo_m_pos).symm
      have hproduct_nonneg : 0 ≤ (k - 1) * (m - 1) := Nat.zero_le _
      nlinarith

/-- Once the nat demand bounds are packed into next-stage subsets,
every point of the next relaxation satisfies the resulting rounded inequality. -/
private lemma nat_dotProduct_le_of_next_stage
    {s k : ℕ}
    {x : Fin n → ℝ}
    {a : Fin n → ℕ}
    (hx : x ∈ stage n (s + 1))
    (ha_bound : ∀ i : Fin n, a i ≤ k)
    (ha_sum : ∑ i : Fin n, a i ≤ k * Nat.min n (2 ^ (s + 1) + 1)) :
    (fun i ↦ (a i : ℝ)) ⬝ᵥ x ≤ (k : ℝ) := by
  obtain ⟨B, hB_card, hB_dom⟩ :=
    Finset.exists_bounded_subsets_covering_demand (n := n) ha_bound ha_sum
  have hx_nonneg : ∀ i : Fin n, 0 ≤ x i :=
    (mem_stage_iff.mp hx).1
  have hsubset_bound : ∀ q : Fin k, (B q).sum x ≤ 1 := by
    intro q
    exact sum_le_one_of_card_le (n := n) (t := s + 1) hx (hB_card q)
  have hcoord_le :
      ∑ i : Fin n, (a i : ℝ) * x i ≤
        ∑ i : Fin n, (((∑ q : Fin k, if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB_dom i) (hx_nonneg i)
  have hrewrite :
      ∑ i : Fin n, (((∑ q : Fin k, if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i) =
        ∑ q : Fin k, (B q).sum x := by
    -- Swap the packed subset count with the coordinate sum.
    calc
      ∑ i : Fin n, (((∑ q : Fin k, if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i)
          = ∑ i : Fin n, ∑ q : Fin k, (((if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              rw [Nat.cast_sum, Finset.sum_mul]
      _ = ∑ q : Fin k, ∑ i : Fin n, (((if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i) := by
            rw [Finset.sum_comm]
      _ = ∑ q : Fin k, (B q).sum x := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            calc
              ∑ i : Fin n, (((if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i)
                  = ∑ i : Fin n, if i ∈ B q then x i else 0 := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      by_cases hiB : i ∈ B q <;> simp [hiB]
              _ = (B q).sum x := by
                    refine
                      (Finset.sum_ite_mem (s := Finset.univ) (t := B q) (f := x)).trans ?_
                    simp
  calc
    (fun i ↦ (a i : ℝ)) ⬝ᵥ x = ∑ i : Fin n, (a i : ℝ) * x i := by
      rfl
    _ ≤ ∑ i : Fin n, (((∑ q : Fin k, if i ∈ B q then 1 else 0 : ℕ) : ℝ) * x i) := hcoord_le
    _ = ∑ q : Fin k, (B q).sum x := hrewrite
    _ ≤ ∑ q : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro q hq
          exact hsubset_bound q
    _ = (k : ℝ) := by
          simp

/-- One pure-integer Chvátal closure step sends the threshold subset-sum relaxation at stage
`s` to the relaxation at stage `s + 1`, whose active subset size is `min(n, 2^(s + 1) + 1)`. -/
lemma closure_stage
    (s : ℕ) :
    ChvatalClosure.pureInteger (stage n s) =
      stage n (s + 1) := by
  by_cases hsat : Nat.min n (2 ^ s + 1) = n
  · -- Once the current stage is the simplex, the next stage is the same simplex.
    exact closure_stage_of_saturated
      (n := n) (s := s) hsat
  · -- The current threshold is strictly below the dimension.
    have hsat_ne : Nat.min n (2 ^ s + 1) ≠ n := hsat
    have hpow_lt_n : 2 ^ s + 1 < n := by
      by_contra hcontra
      have hn_le : n ≤ 2 ^ s + 1 := by omega
      exact hsat_ne (Nat.min_eq_left hn_le)
    let m := Nat.min n (2 ^ s + 1)
    let r := Nat.min n (2 ^ (s + 1) + 1)
    have hm_eq : m = 2 ^ s + 1 := by
      exact Nat.min_eq_right (le_of_lt hpow_lt_n)
    have hm_pos : 0 < m := by
      rw [hm_eq]
      positivity
    have hm_le_r : m ≤ r := by
      rw [hm_eq]
      dsimp [r]
      exact le_min (le_of_lt hpow_lt_n) (by omega)
    have hr_lt_two_m : r < 2 * m := by
      rw [hm_eq]
      dsimp [r]
      have hmin_lt : Nat.min n (2 ^ (s + 1) + 1) < 2 ^ (s + 1) + 2 := by
        exact lt_of_le_of_lt (Nat.min_le_right n (2 ^ (s + 1) + 1)) (by omega)
      omega
    ext x
    constructor
    · intro hx
      rw [ChvatalClosure.mem_pureInteger_iff] at hx
      rw [mem_stage_iff]
      refine ⟨hx.1.1, ?_⟩
      intro J hJ
      have hvalidJ :
          is_valid_inequality
            (stage n s)
            (fun i ↦ ↑(if i ∈ J then (1 : ℤ) else 0 : ℤ))
            ((J.card : ℝ) / (m : ℝ)) := by
        rw [is_valid_inequality_iff]
        intro y hy
        -- The averaged subset-counting bound packages the exact forward cut.
        have hsum_le :
            J.sum y ≤ (J.card : ℝ) / (m : ℝ) :=
          next_stage_sum_le_average_bound (n := n) (s := s)
            hsat_ne hy (by simpa [r] using hJ)
        calc
          (fun i ↦ ↑(if i ∈ J then (1 : ℤ) else 0 : ℤ)) ⬝ᵥ y
              = ∑ i : Fin n, if i ∈ J then (1 : ℝ) * y i else 0 := by
                  simp [dotProduct]
          _ = J.sum y := by
                refine
                  (Finset.sum_ite_mem (s := Finset.univ) (t := J)
                    (f := fun i : Fin n ↦ (1 : ℝ) * y i)).trans ?_
                simp
          _ ≤ (J.card : ℝ) / (m : ℝ) := hsum_le
      have hcut :
          (fun i ↦ ↑(if i ∈ J then (1 : ℤ) else 0 : ℤ)) ⬝ᵥ x ≤
            ((Int.floor ((J.card : ℝ) / (m : ℝ)) : ℤ) : ℝ) :=
        hx.2 (fun i ↦ if i ∈ J then (1 : ℤ) else 0) ((J.card : ℝ) / (m : ℝ)) hvalidJ
      have hm_pos_real : 0 < (m : ℝ) := by
        exact_mod_cast hm_pos
      have hfloor_one :
          Int.floor ((J.card : ℝ) / (m : ℝ)) = 1 := by
        have hJ_ge : m ≤ J.card := by
          rw [hJ]
          exact hm_le_r
        have hJ_lt : J.card < 2 * m := by
          rw [hJ]
          exact hr_lt_two_m
        -- Keep the floor arithmetic behind the dedicated division helper.
        exact floor_div_card_eq_one (n := n) hm_pos hJ_ge hJ_lt
      have hsum_cut :
          J.sum x ≤ 1 := by
        calc
          J.sum x = ∑ i : Fin n, if i ∈ J then (1 : ℝ) * x i else 0 := by
              symm
              refine
                (Finset.sum_ite_mem (s := Finset.univ) (t := J)
                  (f := fun i : Fin n ↦ (1 : ℝ) * x i)).trans ?_
              simp
          _ = (fun i ↦ ↑(if i ∈ J then (1 : ℤ) else 0 : ℤ)) ⬝ᵥ x := by
                simp [dotProduct]
          _ ≤ ((Int.floor ((J.card : ℝ) / (m : ℝ)) : ℤ) : ℝ) := hcut
          _ = 1 := by simp [hfloor_one]
      exact hsum_cut
    · intro hx
      rw [mem_stage_iff] at hx
      rw [ChvatalClosure.mem_pureInteger_iff]
      refine ⟨⟨hx.1, ?_⟩, ?_⟩
      · intro I hI
        exact sum_le_one_of_card_le (n := n) (t := s + 1)
          ⟨hx.1, hx.2⟩ (by
            rw [hI]
            exact hm_le_r)
      · intro c d hvalid
        have hvalidPos :
            is_valid_inequality
              (stage n s)
              (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) d :=
          valid_positivePart_on_stage (n := n)
            (s := s) hvalid
        let a : Fin n → ℕ := fun i ↦ Int.toNat (max (c i) 0)
        have ha_cast :
            (fun i ↦ (a i : ℝ)) = (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) := by
          funext i
          have hmax_nonneg : 0 ≤ max (c i) 0 := le_max_right _ _
          dsimp [a]
          exact_mod_cast (Int.toNat_of_nonneg hmax_nonneg)
        obtain ⟨ha_bound, ha_sum⟩ :=
          nat_valid_bounds_of_unsaturated (n := n) (s := s)
            (a := a) (d := d) hsat_ne (by simpa [ha_cast] using hvalidPos)
        have hnat_cut :
            (fun i ↦ (a i : ℝ)) ⬝ᵥ x ≤ (Int.toNat (Int.floor d) : ℝ) :=
          nat_dotProduct_le_of_next_stage (n := n) (s := s)
            (x := x) (a := a) (k := Int.toNat (Int.floor d)) ⟨hx.1, hx.2⟩ ha_bound ha_sum
        have hfloor_nonneg : 0 ≤ Int.floor d := by
          have hd_nonneg : 0 ≤ d := by
            simpa using is_valid_inequality_iff.mp hvalidPos (zero_mem_stage n s)
          exact Int.floor_nonneg.mpr hd_nonneg
        have hk_cast :
            (Int.toNat (Int.floor d) : ℝ) = ((Int.floor d : ℤ) : ℝ) := by
          exact_mod_cast (Int.toNat_of_nonneg hfloor_nonneg)
        have horig_le_pos :
            (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤
              (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) ⬝ᵥ x := by
          -- On the nonnegative next-stage point, dropping negative coefficients can only
          -- increase the dot product.
          refine Finset.sum_le_sum ?_
          intro i hi
          have hci_le : (c i : ℝ) ≤ ((max (c i) 0 : ℤ) : ℝ) := by
            exact_mod_cast (le_max_left (c i) 0)
          exact mul_le_mul_of_nonneg_right hci_le (hx.1 i)
        calc
          (fun i ↦ (c i : ℝ)) ⬝ᵥ x
              ≤ (fun i ↦ ((max (c i) 0 : ℤ) : ℝ)) ⬝ᵥ x := horig_le_pos
          _ = (fun i ↦ (a i : ℝ)) ⬝ᵥ x := by rw [ha_cast]
          _ ≤ (Int.toNat (Int.floor d) : ℝ) := hnat_cut
          _ = ((Int.floor d : ℤ) : ℝ) := hk_cast

/-- When `n ≥ 3`, the `(t + 1)`-st pure-integer Chvátal iterate of the pairwise packing
polyhedron is the threshold subset-sum relaxation at stage `t + 1`. -/
theorem closure_iterate_succ_eq_stage
    (hn : 3 ≤ n) (t : ℕ) :
    (ChvatalClosure.pureInteger^[t + 1]) (polyhedron n) =
      stage n (t + 1) := by
  have hn_two : 2 ≤ n := by
    omega
  have hpoly :
      polyhedron n = stage n 0 :=
    polyhedron_eq_stage_zero hn_two
  have hstep := closure_stage (n := n)
  induction t with
  | zero =>
      -- The first iterate is the one-step closure of the stage-`0` presentation of `P`.
      calc
        (ChvatalClosure.pureInteger^[0 + 1]) (polyhedron n)
            = ChvatalClosure.pureInteger (polyhedron n) := by
                simp
        _ = ChvatalClosure.pureInteger (stage n 0) := by
              rw [hpoly]
        _ = stage n (0 + 1) := hstep 0
  | succ t ih =>
      -- Push one closure step through the induction hypothesis and then apply the uniform step.
      calc
        (ChvatalClosure.pureInteger^[Nat.succ t + 1]) (polyhedron n)
            = ChvatalClosure.pureInteger
                ((ChvatalClosure.pureInteger^[t + 1]) (polyhedron n)) := by
                  simp [Function.iterate_succ_apply']
        _ = ChvatalClosure.pureInteger (stage n (t + 1)) := by
              rw [ih]
        _ = stage n ((t + 1) + 1) := hstep (t + 1)
        _ = stage n (Nat.succ t + 1) := by
              simp [Nat.add_assoc]

/-- When `n ≥ 3`, membership in the positive Chvátal iterates of the pairwise packing
polyhedron is described by nonnegativity together with the subset-sum bounds
`∑_{i ∈ I} x_i ≤ 1` for all subsets `I` of cardinality `min(n, 2^(t + 1) + 1)`. -/
theorem mem_closure_iterate_succ_iff
    (hn : 3 ≤ n)
    {t : ℕ}
    {x : Fin n → ℝ} :
    x ∈ (ChvatalClosure.pureInteger^[t + 1]) (polyhedron n) ↔
      (∀ i : Fin n, 0 ≤ x i) ∧
        ∀ I : Finset (Fin n),
          I.card = Nat.min n (2 ^ (t + 1) + 1) → I.sum x ≤ 1 := by
  rw [closure_iterate_succ_eq_stage hn t]
  rfl

/-- On every positive stage, the constant witness with denominator
`2^(t + 1) - 1` survives in the `t`-th subset-sum relaxation. -/
private lemma uniform_witness_mem_stage
    {t : ℕ} (ht : 1 ≤ t) :
    (fun _ : Fin n ↦ (1 : ℝ) / ((2 ^ (t + 1) - 1 : ℕ) : ℝ)) ∈
      stage n t := by
  rw [mem_stage_iff]
  refine ⟨?_, ?_⟩
  · -- The constant witness is coordinatewise nonnegative because its denominator is positive.
    intro i
    have hpow_ge_four : 4 ≤ 2 ^ (t + 1) := by
      simpa using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ t + 1) :
          2 ^ 2 ≤ 2 ^ (t + 1))
    have hden_pos_nat : 0 < 2 ^ (t + 1) - 1 := by
      omega
    have hden_pos : 0 < (((2 ^ (t + 1) - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hden_pos_nat
    exact (one_div_pos.mpr hden_pos).le
  · intro I hI
    -- Rewrite the subset sum of the constant vector and compare the cardinality to the denominator.
    have hpow_ge_four : 4 ≤ 2 ^ (t + 1) := by
      simpa using
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ t + 1) :
          2 ^ 2 ≤ 2 ^ (t + 1))
    have hden_pos_nat : 0 < 2 ^ (t + 1) - 1 := by
      omega
    have hden_pos : 0 < (((2 ^ (t + 1) - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hden_pos_nat
    have hbound_nat : I.card ≤ 2 ^ (t + 1) - 1 := by
      rw [hI]
      refine (Nat.min_le_right n (2 ^ t + 1)).trans ?_
      have hpow_ge_two : 2 ≤ 2 ^ t := by
        simpa using
          (Nat.pow_le_pow_right (by decide : 0 < 2) ht : 2 ^ 1 ≤ 2 ^ t)
      omega
    have hbound : (I.card : ℝ) ≤ (((2 ^ (t + 1) - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hbound_nat
    have hinv_nonneg : 0 ≤ ((((2 ^ (t + 1) - 1 : ℕ) : ℝ))⁻¹) := by
      positivity
    have hsum :
        I.sum (fun _ : Fin n ↦ (1 : ℝ) / ((2 ^ (t + 1) - 1 : ℕ) : ℝ)) =
          (I.card : ℝ) * ((((2 ^ (t + 1) - 1 : ℕ) : ℝ))⁻¹) := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    calc
      I.sum (fun _ : Fin n ↦ (1 : ℝ) / ((2 ^ (t + 1) - 1 : ℕ) : ℝ))
          = (I.card : ℝ) * ((((2 ^ (t + 1) - 1 : ℕ) : ℝ))⁻¹) := hsum
      _ ≤ (((2 ^ (t + 1) - 1 : ℕ) : ℝ)) * ((((2 ^ (t + 1) - 1 : ℕ) : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_right hbound hinv_nonneg
      _ = 1 := by
            rw [mul_inv_cancel₀ hden_pos.ne']

/-- When `n ≥ 3`, the all-ones inequality with right-hand side one is valid on the
`(Nat.log 2 n + 1)`-st pure-integer Chvátal iterate of the pairwise packing polyhedron. -/
theorem sum_le_one_valid_on_log_iterate
    (hn : 3 ≤ n) :
    is_valid_inequality
      ((ChvatalClosure.pureInteger^[Nat.log 2 n + 1]) (polyhedron n))
      (1 : Fin n → ℝ) 1 := by
  rw [is_valid_inequality.ones_le_one_iff]
  intro x hx
  -- Move to the explicit subset-sum description of the logarithmic iterate.
  rw [closure_iterate_succ_eq_stage hn (Nat.log 2 n)] at hx
  rw [mem_stage_iff] at hx
  have hmin : Nat.min n (2 ^ (Nat.log 2 n + 1) + 1) = n := by
    apply Nat.min_eq_left
    have hpow : n < 2 ^ (Nat.log 2 n + 1) := by
      exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
    omega
  have hfull :
      (Finset.univ : Finset (Fin n)).sum x ≤ 1 :=
    hx.2 Finset.univ (by simp [hmin])
  simpa using hfull

/-- For `n ≥ 3`, if the all-ones inequality with right-hand side one has pure-integer
Chvátal rank `k` on the pairwise packing polyhedron, then `⌊log₂ n⌋ ≤ k`. -/
theorem log_le_sum_rank
    (hn : 3 ≤ n)
    {k : ℕ}
    (hk : IterationRank.IsInequalityRank ChvatalClosure.pureInteger
      (polyhedron n) (1 : Fin n → ℝ) 1 k) :
    Nat.log 2 n ≤ k := by
  by_contra hbound
  have hklt : k < Nat.log 2 n := by
    exact lt_of_not_ge hbound
  have hnotvalid :
      ¬ is_valid_inequality
        ((ChvatalClosure.pureInteger^[k]) (polyhedron n))
        (1 : Fin n → ℝ) 1 := by
    cases k with
    | zero =>
        intro hvalid
        rw [is_valid_inequality.ones_le_one_iff] at hvalid
        let x : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
        have hx_mem : x ∈ polyhedron n := by
          rw [mem_polyhedron_iff]
          refine ⟨?_, ?_⟩
          · intro i
            norm_num [x]
          · intro i j hij
            norm_num [x]
        have hsum_le : ∑ j : Fin n, x j ≤ 1 := hvalid hx_mem
        have hsum_eq : ∑ j : Fin n, x j = (n : ℝ) * (1 / 2 : ℝ) := by
          simp [x, Finset.sum_const, nsmul_eq_mul]
        have hn_real : (3 : ℝ) ≤ n := by
          exact_mod_cast hn
        rw [hsum_eq] at hsum_le
        nlinarith
    | succ j =>
        intro hvalid
        rw [is_valid_inequality.ones_le_one_iff] at hvalid
        let x : Fin n → ℝ := fun _ ↦ (1 : ℝ) / ((2 ^ (j + 2) - 1 : ℕ) : ℝ)
        have hx_mem_subset :
            x ∈ stage n (j + 1) :=
          uniform_witness_mem_stage
            (t := j + 1) (Nat.succ_le_succ (Nat.zero_le j))
        have hx_mem_iterate :
            x ∈ (ChvatalClosure.pureInteger^[j + 1]) (polyhedron n) := by
          rw [closure_iterate_succ_eq_stage hn j]
          exact hx_mem_subset
        have hsum_le : ∑ i : Fin n, x i ≤ 1 := hvalid hx_mem_iterate
        have hjlt : j + 1 < Nat.log 2 n := by
          simpa using hklt
        have hn0 : n ≠ 0 := by
          exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hn)
        have hpow_le : 2 ^ (j + 2) ≤ n := by
          refine (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hjlt)).trans ?_
          exact Nat.pow_log_le_self 2 hn0
        have hden_lt_nat : 2 ^ (j + 2) - 1 < n := by
          omega
        have hpow_ge_four : 4 ≤ 2 ^ (j + 2) := by
          simpa using
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ j + 2) :
              2 ^ 2 ≤ 2 ^ (j + 2))
        have hden_pos_nat : 0 < 2 ^ (j + 2) - 1 := by
          omega
        have hden_pos : 0 < (((2 ^ (j + 2) - 1 : ℕ) : ℝ)) := by
          exact_mod_cast hden_pos_nat
        have hden_lt : (((2 ^ (j + 2) - 1 : ℕ) : ℝ)) < n := by
          exact_mod_cast hden_lt_nat
        have hsum_eq : ∑ i : Fin n, x i = (n : ℝ) * (1 / (((2 ^ (j + 2) - 1 : ℕ) : ℝ))) := by
          simp [x, Finset.sum_const, nsmul_eq_mul]
        have hsum_gt : 1 < ∑ i : Fin n, x i := by
          rw [hsum_eq]
          simpa [div_eq_mul_inv] using (one_lt_div hden_pos).2 hden_lt
        linarith
  exact hnotvalid hk.valid_on_iterate

/-- If the all-ones inequality with right-hand side one has pure-integer Chvátal rank
`k` on the pairwise packing polyhedron, then `k ≤ ⌊log₂ n⌋ + 1`. -/
theorem sum_rank_le_log_add_one
    {k : ℕ}
    (hk : IterationRank.IsInequalityRank ChvatalClosure.pureInteger
      (polyhedron n) (1 : Fin n → ℝ) 1 k) :
    k ≤ Nat.log 2 n + 1 := by
  by_cases hn : 3 ≤ n
  · -- For `n ≥ 3`, the logarithmic iterate is already valid.
    by_contra hbound
    have hkgt : Nat.log 2 n + 1 < k := by
      exact lt_of_not_ge hbound
    have hnot :
        ¬ is_valid_inequality
          ((ChvatalClosure.pureInteger^[Nat.log 2 n + 1]) (polyhedron n))
          (1 : Fin n → ℝ) 1 :=
      hk.not_valid_on_iterate hkgt
    exact hnot (sum_le_one_valid_on_log_iterate hn)
  · have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by
      omega
    rcases hn_cases with rfl | rfl | rfl
    · -- In dimension `0`, the inequality is already valid on `P`, so the rank is `0`.
      have hvalidP : is_valid_inequality (polyhedron 0) (1 : Fin 0 → ℝ) 1 := by
        rw [is_valid_inequality.ones_le_one_iff]
        intro x hx
        simp
      have hk_zero : k = 0 := by
        cases k with
        | zero =>
            rfl
        | succ j =>
            exfalso
            exact (hk.not_valid_on_iterate (j := 0) (Nat.succ_pos _)) (by simpa using hvalidP)
      omega
    · -- In dimension `1`, the inequality is not valid on the pure-integer hull at all.
      exfalso
      let x : Fin 1 → ℝ := fun _ ↦ (2 : ℝ)
      have hx_mem_poly : x ∈ polyhedron 1 := by
        rw [mem_polyhedron_iff]
        refine ⟨?_, ?_⟩
        · intro i
          fin_cases i
          norm_num [x]
        · intro i j hij
          fin_cases i
          fin_cases j
          cases hij
      have hx_mem_int : x ∈ integerVectors 1 := by
        rw [mem_integerVectors_iff_forall]
        intro i
        fin_cases i
        exact ⟨2, by norm_num [x]⟩
      have hx_hull : x ∈ IntegerHull.hull (polyhedron 1) := by
        rw [IntegerHull.hull_eq_convexHull]
        exact subset_convexHull ℝ _ ⟨hx_mem_poly, hx_mem_int⟩
      have hvalidHull :
          ∀ ⦃y : Fin 1 → ℝ⦄,
            y ∈ IntegerHull.hull (polyhedron 1) →
              ∑ i : Fin 1, y i ≤ 1 :=
        (is_valid_inequality.ones_le_one_iff
          (Q := IntegerHull.hull (polyhedron 1))).1 hk.valid_on_integer_hull
      have hsum_gt : 1 < ∑ i : Fin 1, x i := by
        simp [x]
      have hsum_le : ∑ i : Fin 1, x i ≤ 1 := hvalidHull hx_hull
      linarith
    · -- In dimension `2`, the pairwise inequality is already the target inequality.
      have hvalidP : is_valid_inequality (polyhedron 2) (1 : Fin 2 → ℝ) 1 := by
        rw [is_valid_inequality.ones_le_one_iff]
        intro x hx
        have hpair :=
          (mem_polyhedron_iff.mp hx).2 (show (0 : Fin 2) < 1 by decide)
        simpa [Fin.sum_univ_two] using hpair
      have hk_zero : k = 0 := by
        cases k with
        | zero =>
            rfl
        | succ j =>
            exfalso
            exact (hk.not_valid_on_iterate (j := 0) (Nat.succ_pos _)) (by simpa using hvalidP)
      omega

end PairwisePacking
