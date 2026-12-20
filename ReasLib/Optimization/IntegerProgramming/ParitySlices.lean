/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ParityPolytope
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ReasLib.Optimization.IntegerProgramming.ZeroOne

/-!
# Last-coordinate slices of parity polyhedra

Fixing the last coordinate at `t` rewrites the parity inequalities as two
families on the preceding coordinates, indexed by even and odd subsets.
At `t = 0` and `t = 1`, the slices reduce to the lower-dimensional
parity polyhedra, with the two families interchanged at the second endpoint.
For interior slices, the module proves that endpoint combinations with weights
`1 - t` and `t` satisfy the slice inequalities and develops bounds for
splitting a prefix vector into two scaled box vectors.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.9.
-/

@[expose] public section

open scoped BigOperators

namespace ReasLib.Optimization.IntegerProgramming

/-- The `castSucc`-coordinates of a subset of `Fin (n + 1)`. -/
def prefixFinset {n : ℕ} (T : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ T

/-- Adding a last coordinate `0` preserves the `0/1` property. -/
lemma is_zero_one_vector_snoc_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    is_zero_one_vector (Fin.snoc x 0) := by
  -- Split the coordinates into the old ones and the new last coordinate.
  simp only [is_zero_one_vector_iff] at hx ⊢
  rw [Fin.forall_fin_succ']
  constructor
  · intro i
    simpa using hx i
  · left
    simp

/-- Adding a last coordinate `1` preserves the `0/1` property. -/
lemma is_zero_one_vector_snoc_one {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    is_zero_one_vector (Fin.snoc x 1) := by
  -- Split the coordinates into the old ones and the new last coordinate.
  simp only [is_zero_one_vector_iff] at hx ⊢
  rw [Fin.forall_fin_succ']
  constructor
  · intro i
    simpa using hx i
  · right
    simp

/-- Membership in `prefixFinset` is exactly membership of the
corresponding `castSucc` index in the ambient subset. -/
lemma mem_prefixFinset {n : ℕ} {T : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ prefixFinset T ↔ i.castSucc ∈ T := by
  -- `prefixFinset` is defined by filtering the universal finite set by the `castSucc` membership
  -- test, so the membership condition simplifies directly.
  simp [prefixFinset]

/-- The new last coordinate does not belong to a `castSucc` image. -/
private lemma last_not_mem_castSuccFinset {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ (S.map Fin.castSuccEmb) := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last i (by simpa only [Fin.castSuccEmb_apply] using hi)

/-- A subset of `Fin (n + 1)` is recovered from its prefix part, with
the last index reinserted exactly when it was present originally. -/
lemma prefixFinset_last_split {n : ℕ} (T : Finset (Fin (n + 1))) :
    ((Fin.last n ∉ T) → ((prefixFinset T).map Fin.castSuccEmb) = T) ∧
      ((Fin.last n ∈ T) → insert (Fin.last n) ((prefixFinset T).map Fin.castSuccEmb) = T) := by
  have hmem (i : Fin n) : i.castSucc ∈ (prefixFinset T).map Fin.castSuccEmb ↔
      i ∈ prefixFinset T := by
    simpa only [Fin.castSuccEmb_apply] using
      (Finset.mem_map' (a := i) (s := prefixFinset T) Fin.castSuccEmb)
  constructor
  · intro hlast
    -- If the last index is absent, every element of `T` already lies in the `castSucc` image of
    -- its prefix coordinates.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · constructor
      · intro hi
        exact (mem_prefixFinset).1 ((hmem j).1 hi)
      · intro hi
        exact (hmem j).2 ((mem_prefixFinset).2 hi)
    · constructor
      · intro hi
        exact (last_not_mem_castSuccFinset (prefixFinset T) hi).elim
      · intro hi
        exact False.elim (hlast hi)
  · intro hlast
    -- If the last index is present, the same prefix reconstruction works after inserting it back.
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · constructor
      · intro hi
        have hi' : j.castSucc ∈ ((prefixFinset T).map Fin.castSuccEmb) := by
          simpa [Fin.castSucc_ne_last j] using hi
        exact (mem_prefixFinset).1 ((hmem j).1 hi')
      · intro hi
        have hi' : j.castSucc ∈ ((prefixFinset T).map Fin.castSuccEmb) := by
          exact (hmem j).2 ((mem_prefixFinset).2 hi)
        simp [Fin.castSucc_ne_last j, hi']
    · constructor
      · intro _
        exact hlast
      · intro _
        simp

/-- The complement of a `castSucc` image contributes the prefix
complement and the last coordinate. -/
lemma sum_compl_castSuccFinset_snoc {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (r : ℝ) :
    (Finset.univ \ (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) = (Finset.univ \ S).sum x + r := by
  -- Compare the partition equalities on `Fin (n + 1)` and on `Fin n`.
  have hsucc :
      (Finset.univ \ (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) + (S.map Fin.castSuccEmb).sum (Fin.snoc x r) =
        Finset.univ.sum (Fin.snoc x r) := by
    exact Finset.sum_sdiff (Finset.subset_univ (S.map Fin.castSuccEmb))
  have hprefix :
      (Finset.univ \ S).sum x + S.sum x = Finset.univ.sum x := by
    exact Finset.sum_sdiff (Finset.subset_univ S)
  simp only [Finset.sum_map, Fin.castSuccEmb_apply, Fin.snoc_castSucc] at hsucc
  rw [Fin.sum_univ_castSucc] at hsucc
  have hsucc' :
      (Finset.univ \ (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) + S.sum x =
        Finset.univ.sum x + r := by
    simpa using hsucc
  linarith

/-- Appending a trailing `0` preserves the number of `1`-coordinates. -/
lemma one_coordinate_count_snoc_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    one_coordinate_count (Fin.snoc x 0) = one_coordinate_count x := by
  have hsnoc : is_zero_one_vector (Fin.snoc x 0) := is_zero_one_vector_snoc_zero hx
  -- Compare the count with the total coordinate sum on the `0/1` vectors.
  have hcount_real :
      (one_coordinate_count (Fin.snoc x 0) : ℝ) = (one_coordinate_count x : ℝ) := by
    calc
      (one_coordinate_count (Fin.snoc x 0) : ℝ) = Finset.univ.sum (Fin.snoc x 0) := by
        symm
        simpa [one_coordinate_count] using
          sum_eq_card_filter_of_zero_one (Fin.snoc x 0) Finset.univ hsnoc
      _ = Finset.univ.sum x := by
        rw [Fin.sum_univ_castSucc]
        simp
      _ = (one_coordinate_count x : ℝ) := by
        simpa [one_coordinate_count] using
          sum_eq_card_filter_of_zero_one x Finset.univ hx
  exact_mod_cast hcount_real

/-- Appending a trailing `1` increases the number of `1`-coordinates by
one. -/
lemma one_coordinate_count_snoc_one {n : ℕ} {x : Fin n → ℝ}
    (hx : is_zero_one_vector x) :
    one_coordinate_count (Fin.snoc x 1) = one_coordinate_count x + 1 := by
  have hsnoc : is_zero_one_vector (Fin.snoc x 1) := is_zero_one_vector_snoc_one hx
  -- Compare the count with the total coordinate sum on the `0/1` vectors.
  have hcount_real :
      (one_coordinate_count (Fin.snoc x 1) : ℝ) = (one_coordinate_count x : ℝ) + 1 := by
    calc
      (one_coordinate_count (Fin.snoc x 1) : ℝ) = Finset.univ.sum (Fin.snoc x 1) := by
        symm
        simpa [one_coordinate_count] using
          sum_eq_card_filter_of_zero_one (Fin.snoc x 1) Finset.univ hsnoc
      _ = Finset.univ.sum x + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp
      _ = (one_coordinate_count x : ℝ) + 1 := by
        congr 1
        simpa [one_coordinate_count] using
          sum_eq_card_filter_of_zero_one x Finset.univ hx
  exact_mod_cast hcount_real

/-- The successor even and odd binary sets are unions of their two last-coordinate slices.
Appending zero preserves parity, and appending one reverses it. -/
lemma parity_zero_one_vectors_succ_decompose (n : ℕ) :
    (even_zero_one_vectors (n + 1) =
      ((fun x : Fin n → ℝ ↦ Fin.snoc x 0) '' even_zero_one_vectors n) ∪
        ((fun x : Fin n → ℝ ↦ Fin.snoc x 1) '' odd_zero_one_vectors n)) ∧
    (odd_zero_one_vectors (n + 1) =
      ((fun x : Fin n → ℝ ↦ Fin.snoc x 0) '' odd_zero_one_vectors n) ∪
        ((fun x : Fin n → ℝ ↦ Fin.snoc x 1) '' even_zero_one_vectors n)) := by
  constructor
  · ext y
    constructor
    · intro hy
      rcases hy with ⟨hy_zero_one, hy_even⟩
      let x : Fin n → ℝ := fun i ↦ y i.castSucc
      have hx_zero_one : is_zero_one_vector x := by
        -- The prefix coordinates inherit the `0/1` property directly from `y`.
        intro i
        simpa [x] using hy_zero_one i.castSucc
      have hy_snoc : Fin.snoc x (y (Fin.last n)) = y := by
        -- Rebuild `y` from its prefix and its last coordinate.
        change Fin.snoc (Fin.init y) (y (Fin.last n)) = y
        exact Fin.snoc_init_self (q := y)
      rcases hy_zero_one (Fin.last n) with hlast | hlast
      · have hy_zero : Fin.snoc x 0 = y := by
          simpa [hlast] using hy_snoc
        left
        refine ⟨x, ?_, hy_zero⟩
        refine ⟨hx_zero_one, ?_⟩
        -- Appending `0` leaves the parity of the number of `1`-coordinates unchanged.
        have hy_even_zero : Even (one_coordinate_count (Fin.snoc x 0)) := by
          simpa [← hy_zero] using hy_even
        simpa [one_coordinate_count_snoc_zero hx_zero_one] using hy_even_zero
      · have hy_one : Fin.snoc x 1 = y := by
          simpa [hlast] using hy_snoc
        right
        refine ⟨x, ?_, hy_one⟩
        refine ⟨hx_zero_one, ?_⟩
        -- If the last coordinate is `1`, then removing it flips even parity to odd parity.
        have hy_even_one : Even (one_coordinate_count (Fin.snoc x 1)) := by
          simpa [← hy_one] using hy_even
        have hy_even_snoc : Even (one_coordinate_count x + 1) := by
          simpa [one_coordinate_count_snoc_one hx_zero_one] using hy_even_one
        exact Nat.not_even_iff_odd.mp ((Nat.even_add_one).1 hy_even_snoc)
    · intro hy
      rcases hy with hy | hy
      · rcases hy with ⟨x, hx, rfl⟩
        rcases hx with ⟨hx_zero_one, hx_even⟩
        refine ⟨is_zero_one_vector_snoc_zero hx_zero_one, ?_⟩
        -- The `snoc 0` branch preserves even parity.
        simpa [one_coordinate_count_snoc_zero hx_zero_one] using hx_even
      · rcases hy with ⟨x, hx, rfl⟩
        rcases hx with ⟨hx_zero_one, hx_odd⟩
        refine ⟨is_zero_one_vector_snoc_one hx_zero_one, ?_⟩
        -- The `snoc 1` branch turns odd parity into even parity.
        simpa [one_coordinate_count_snoc_one hx_zero_one] using hx_odd.add_one
  · ext y
    constructor
    · intro hy
      rcases hy with ⟨hy_zero_one, hy_odd⟩
      let x : Fin n → ℝ := fun i ↦ y i.castSucc
      have hx_zero_one : is_zero_one_vector x := by
        -- The prefix coordinates again inherit the `0/1` property from `y`.
        intro i
        simpa [x] using hy_zero_one i.castSucc
      have hy_snoc : Fin.snoc x (y (Fin.last n)) = y := by
        -- Rebuild `y` from its prefix and its last coordinate.
        change Fin.snoc (Fin.init y) (y (Fin.last n)) = y
        exact Fin.snoc_init_self (q := y)
      rcases hy_zero_one (Fin.last n) with hlast | hlast
      · have hy_zero : Fin.snoc x 0 = y := by
          simpa [hlast] using hy_snoc
        left
        refine ⟨x, ?_, hy_zero⟩
        refine ⟨hx_zero_one, ?_⟩
        -- Appending `0` leaves odd parity unchanged.
        have hy_odd_zero : Odd (one_coordinate_count (Fin.snoc x 0)) := by
          simpa [← hy_zero] using hy_odd
        simpa [one_coordinate_count_snoc_zero hx_zero_one] using hy_odd_zero
      · have hy_one : Fin.snoc x 1 = y := by
          simpa [hlast] using hy_snoc
        right
        refine ⟨x, ?_, hy_one⟩
        refine ⟨hx_zero_one, ?_⟩
        -- If the last coordinate is `1`, then removing it flips odd parity to even parity.
        have hy_odd_one : Odd (one_coordinate_count (Fin.snoc x 1)) := by
          simpa [← hy_one] using hy_odd
        have hy_odd_snoc : Odd (one_coordinate_count x + 1) := by
          simpa [one_coordinate_count_snoc_one hx_zero_one] using hy_odd_one
        exact Nat.not_odd_iff_even.mp ((Nat.odd_add_one).1 hy_odd_snoc)
    · intro hy
      rcases hy with hy | hy
      · rcases hy with ⟨x, hx, rfl⟩
        rcases hx with ⟨hx_zero_one, hx_odd⟩
        refine ⟨is_zero_one_vector_snoc_zero hx_zero_one, ?_⟩
        -- The `snoc 0` branch preserves odd parity.
        simpa [one_coordinate_count_snoc_zero hx_zero_one] using hx_odd
      · rcases hy with ⟨x, hx, rfl⟩
        rcases hx with ⟨hx_zero_one, hx_even⟩
        refine ⟨is_zero_one_vector_snoc_one hx_zero_one, ?_⟩
        -- The `snoc 1` branch turns even parity into odd parity.
        simpa [one_coordinate_count_snoc_one hx_zero_one] using hx_even.add_one

/-- Appending a trailing `0` preserves membership in the unit box. -/
lemma snoc_zero_mem_box_iff {n : ℕ} {x : Fin n → ℝ} :
    Fin.snoc x 0 ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 ↔ x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  constructor
  · intro hx
    -- Restrict the pointwise bounds on the `snoc` tuple to the prefix coordinates.
    constructor
    · intro i
      simpa using hx.1 i.castSucc
    · intro i
      simpa using hx.2 i.castSucc
  · intro hx
    -- Rebuild the pointwise bounds on the `snoc` tuple from the prefix bounds and the last
    -- coordinate value `0`.
    constructor
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hx.1 j
      · simp
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hx.2 j
      · simp

/-- Appending a trailing `1` preserves membership in the unit box. -/
lemma snoc_one_mem_box_iff {n : ℕ} {x : Fin n → ℝ} :
    Fin.snoc x 1 ∈ Set.Icc (0 : Fin (n + 1) → ℝ) 1 ↔ x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  constructor
  · intro hx
    -- Restrict the pointwise bounds on the `snoc` tuple to the prefix coordinates.
    constructor
    · intro i
      simpa using hx.1 i.castSucc
    · intro i
      simpa using hx.2 i.castSucc
  · intro hx
    -- Rebuild the pointwise bounds on the `snoc` tuple from the prefix bounds and the last
    -- coordinate value `1`.
    constructor
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hx.1 j
      · simp
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa using hx.2 j
      · simp

/-- If the last index is absent, the prefix reconstruction preserves
cardinality. -/
lemma prefixFinset_card_of_last_not_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∉ T) :
    (prefixFinset T).card = T.card := by
  -- Count cards after reconstructing `T` from its prefix part.
  have hsplit : ((prefixFinset T).map Fin.castSuccEmb) = T := (prefixFinset_last_split T).1 hlast
  calc
    (prefixFinset T).card = ((prefixFinset T).map Fin.castSuccEmb).card := by
      exact (Finset.card_map Fin.castSuccEmb).symm
    _ = T.card := by simp [hsplit]

/-- If the last index is present, the ambient set has one more element
than its prefix part. -/
lemma card_eq_prefixFinset_card_add_one_of_last_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (hlast : Fin.last n ∈ T) :
    T.card = (prefixFinset T).card + 1 := by
  -- Count cards after reconstructing `T` by reinserting the last index into its prefix part.
  have hsplit :
      insert (Fin.last n) ((prefixFinset T).map Fin.castSuccEmb) = T :=
    (prefixFinset_last_split T).2 hlast
  calc
    T.card = (insert (Fin.last n) ((prefixFinset T).map Fin.castSuccEmb)).card := by
      simp [hsplit]
    _ = ((prefixFinset T).map Fin.castSuccEmb).card + 1 := by
      simp [last_not_mem_castSuccFinset]
    _ = (prefixFinset T).card + 1 := by
      simp [Finset.card_map]

/-- An odd ambient set without the last index has odd prefix
cardinality. -/
private lemma odd_prefixFinset_card_of_odd_last_not_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (hodd : Odd T.card) (hlast : Fin.last n ∉ T) :
    Odd (prefixFinset T).card := by
  -- The absent-last case does not change cardinality.
  simpa [prefixFinset_card_of_last_not_mem hlast] using hodd

/-- An odd ambient set with the last index has even prefix cardinality. -/
private lemma even_prefixFinset_card_of_odd_last_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (hodd : Odd T.card) (hlast : Fin.last n ∈ T) :
    Even (prefixFinset T).card := by
  -- Removing the distinguished last element flips odd cardinality to even cardinality.
  have hodd' : Odd ((prefixFinset T).card + 1) := by
    simpa [card_eq_prefixFinset_card_add_one_of_last_mem hlast] using hodd
  exact Nat.not_odd_iff_even.mp ((Nat.odd_add_one).1 hodd')

/-- An even ambient set without the last index has even prefix
cardinality. -/
private lemma even_prefixFinset_card_of_even_last_not_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (heven : Even T.card) (hlast : Fin.last n ∉ T) :
    Even (prefixFinset T).card := by
  -- The absent-last case does not change cardinality.
  simpa [prefixFinset_card_of_last_not_mem hlast] using heven

/-- An even ambient set with the last index has odd prefix cardinality. -/
private lemma odd_prefixFinset_card_of_even_last_mem {n : ℕ} {T : Finset (Fin (n + 1))}
    (heven : Even T.card) (hlast : Fin.last n ∈ T) :
    Odd (prefixFinset T).card := by
  -- Removing the distinguished last element flips even cardinality to odd cardinality.
  have heven' : Even ((prefixFinset T).card + 1) := by
    simpa [card_eq_prefixFinset_card_add_one_of_last_mem hlast] using heven
  exact Nat.not_even_iff_odd.mp ((Nat.even_add_one).1 heven')

/-- Deleting the last index from the complement leaves only the prefix
complement contribution. -/
lemma sum_compl_insert_last_castSuccFinset_snoc {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) (r : ℝ) :
    (Finset.univ \ insert (Fin.last n) (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) =
      (Finset.univ \ S).sum x := by
  -- Compare the partition of `Fin (n + 1)` into the inserted set and its complement with the
  -- corresponding partition of the prefix coordinates.
  have hpartition :
      (Finset.univ \ insert (Fin.last n) (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) +
          (insert (Fin.last n) (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) =
        Finset.univ.sum (Fin.snoc x r) := by
    exact Finset.sum_sdiff (Finset.subset_univ _)
  have hinsert :
      (insert (Fin.last n) (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) = S.sum x + r := by
    rw [Finset.sum_insert (last_not_mem_castSuccFinset S), Finset.sum_map]
    simp [add_comm]
  have hprefix :
      (Finset.univ \ S).sum x + S.sum x = Finset.univ.sum x := by
    exact Finset.sum_sdiff (Finset.subset_univ S)
  have hpartition' :
      (Finset.univ \ insert (Fin.last n) (S.map Fin.castSuccEmb)).sum (Fin.snoc x r) +
          (S.sum x + r) =
        Finset.univ.sum x + r := by
    have hpartition'' := hpartition
    rw [hinsert, Fin.sum_univ_castSucc] at hpartition''
    simpa [add_comm, add_left_comm, add_assoc] using hpartition''
  linarith

/-- The normalized odd last-coordinate slice on the prefix variables. -/
def odd_prefix_slice (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧
      (∀ S : Finset (Fin n), Odd S.card →
        S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - 1 + t) ∧
      (∀ S : Finset (Fin n), Even S.card →
        S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - t)}

/-- The normalized even last-coordinate slice on the prefix variables. -/
def even_prefix_slice (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | x ∈ Set.Icc (0 : Fin n → ℝ) 1 ∧
      (∀ S : Finset (Fin n), Odd S.card →
        S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - t) ∧
      (∀ S : Finset (Fin n), Even S.card →
        S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - 1 + t)}

/-- The odd-set inequality on `Fin.snoc x t` rewrites to the exact
shifted prefix inequalities at the appended coordinate. -/
lemma odd_set_inequality_snoc_t_rewrites {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) (t : ℝ) :
    (odd_set_inequality (S.map Fin.castSuccEmb) (Fin.snoc x t) ↔
      S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - 1 + t) ∧
    (odd_set_inequality (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x t) ↔
      S.sum x - (Finset.univ \ S).sum x ≤ (S.card : ℝ) - t) := by
  constructor
  · -- Rewrite the absent-last case to the prefix sum/complement identity and isolate the `t` term.
    unfold odd_set_inequality
    rw [Finset.sum_map, sum_compl_castSuccFinset_snoc, Finset.card_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
    constructor <;> intro h <;> linarith
  · -- Rewrite the present-last case similarly, with the last coordinate contributing through the
    -- inserted set instead of the complement.
    unfold odd_set_inequality
    rw [Finset.sum_insert (last_not_mem_castSuccFinset S), Finset.sum_map,
      sum_compl_insert_last_castSuccFinset_snoc, Finset.card_insert_of_notMem,
      Finset.card_map]
    · simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one]
      constructor <;> intro h <;> linarith
    · exact last_not_mem_castSuccFinset S

/-- Membership of `Fin.snoc x t` in the odd/even parity polyhedra is
equivalent to the fixed-height slice conditions on the prefix coordinates. -/
lemma snoc_mem_parity_polyhedron_iff_prefix_slice {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (Fin.snoc x t ∈ odd_set_polyhedron (n + 1) ↔
      0 ≤ t ∧ t ≤ 1 ∧ x ∈ odd_prefix_slice n t) ∧
    (Fin.snoc x t ∈ even_set_polyhedron (n + 1) ↔
      0 ≤ t ∧ t ≤ 1 ∧ x ∈ even_prefix_slice n t) := by
  constructor
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      have ht0 : 0 ≤ t := by
        simpa using hbox.1 (Fin.last n)
      have ht1 : t ≤ 1 := by
        simpa using hbox.2 (Fin.last n)
      refine ⟨ht0, ht1, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · -- Restrict the ambient box constraints to the prefix coordinates.
        constructor
        · intro i
          simpa using hbox.1 i.castSucc
        · intro i
          simpa using hbox.2 i.castSucc
      · -- The odd-indexed ambient inequalities without the last coordinate give the odd-prefix
        -- slice bounds.
        intro S hSodd
        have hcastOdd : Odd (S.map Fin.castSuccEmb).card := by
          simpa [Finset.card_map] using hSodd
        have hcast :
            odd_set_inequality (S.map Fin.castSuccEmb) (Fin.snoc x t) := by
          exact (Set.mem_iInter.mp hineq) ⟨(S.map Fin.castSuccEmb), hcastOdd⟩
        exact (odd_set_inequality_snoc_t_rewrites S x t).1.mp hcast
      · -- The odd ambient inequalities using the last coordinate become the even-prefix bounds.
        intro S hSeven
        have hinsertOdd : Odd (insert (Fin.last n) (S.map Fin.castSuccEmb)).card := by
          simpa [Finset.card_insert_of_notMem, Finset.card_map,
            last_not_mem_castSuccFinset] using hSeven.add_one
        have hinsert :
            odd_set_inequality (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x t) := by
          exact (Set.mem_iInter.mp hineq) ⟨insert (Fin.last n) (S.map Fin.castSuccEmb), hinsertOdd⟩
        exact (odd_set_inequality_snoc_t_rewrites S x t).2.mp hinsert
    · rintro ⟨ht0, ht1, hxslice⟩
      refine ⟨?_, ?_⟩
      · -- Rebuild the ambient box from the prefix box and the explicit last-coordinate bounds.
        rcases hxslice with ⟨hbox, -, -⟩
        constructor
        · intro i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa using hbox.1 j
          · simpa using ht0
        · intro i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa using hbox.2 j
          · simpa using ht1
      · -- Route correction: the ambient odd-system is now discharged by splitting the odd index
        -- set according to whether it uses the last coordinate and then applying the normalized
        -- prefix-slice bounds.
        rw [Set.mem_iInter]
        intro T
        rcases hxslice with ⟨-, hoddSlice, hevenSlice⟩
        by_cases hlast : Fin.last n ∈ T.1
        · have hsplit :
              insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
            (prefixFinset_last_split T.1).2 hlast
          have hprefixEven : Even (prefixFinset T.1).card :=
            even_prefixFinset_card_of_odd_last_mem T.2 hlast
          have hprefix :
              (prefixFinset T.1).sum x - (Finset.univ \ prefixFinset T.1).sum x ≤
                ((prefixFinset T.1).card : ℝ) - t :=
            hevenSlice (prefixFinset T.1) hprefixEven
          rw [← hsplit]
          exact (odd_set_inequality_snoc_t_rewrites (prefixFinset T.1) x t).2.mpr hprefix
        · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
            (prefixFinset_last_split T.1).1 hlast
          have hprefixOdd : Odd (prefixFinset T.1).card :=
            odd_prefixFinset_card_of_odd_last_not_mem T.2 hlast
          have hprefix :
              (prefixFinset T.1).sum x - (Finset.univ \ prefixFinset T.1).sum x ≤
                ((prefixFinset T.1).card : ℝ) - 1 + t :=
            hoddSlice (prefixFinset T.1) hprefixOdd
          rw [← hsplit]
          exact (odd_set_inequality_snoc_t_rewrites (prefixFinset T.1) x t).1.mpr hprefix
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      have ht0 : 0 ≤ t := by
        simpa using hbox.1 (Fin.last n)
      have ht1 : t ≤ 1 := by
        simpa using hbox.2 (Fin.last n)
      refine ⟨ht0, ht1, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · -- Restrict the ambient box constraints to the prefix coordinates.
        constructor
        · intro i
          simpa using hbox.1 i.castSucc
        · intro i
          simpa using hbox.2 i.castSucc
      · -- For the even ambient polyhedron, odd prefix sets arise from odd ambient sets using the
        -- last coordinate.
        intro S hSodd
        have hinsertEven : Even (insert (Fin.last n) (S.map Fin.castSuccEmb)).card := by
          simpa [Finset.card_insert_of_notMem, Finset.card_map,
            last_not_mem_castSuccFinset] using hSodd.add_one
        have hinsert :
            odd_set_inequality (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x t) := by
          exact (Set.mem_iInter.mp hineq) ⟨insert (Fin.last n) (S.map Fin.castSuccEmb), hinsertEven⟩
        exact (odd_set_inequality_snoc_t_rewrites S x t).2.mp hinsert
      · -- Even prefix sets come from even ambient sets that avoid the last coordinate.
        intro S hSeven
        have hcastEven : Even (S.map Fin.castSuccEmb).card := by
          simpa [Finset.card_map] using hSeven
        have hcast :
            odd_set_inequality (S.map Fin.castSuccEmb) (Fin.snoc x t) := by
          exact (Set.mem_iInter.mp hineq) ⟨(S.map Fin.castSuccEmb), hcastEven⟩
        exact (odd_set_inequality_snoc_t_rewrites S x t).1.mp hcast
    · rintro ⟨ht0, ht1, hxslice⟩
      refine ⟨?_, ?_⟩
      · -- Rebuild the ambient box from the prefix box and the explicit last-coordinate bounds.
        rcases hxslice with ⟨hbox, -, -⟩
        constructor
        · intro i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa using hbox.1 j
          · simpa using ht0
        · intro i
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · simpa using hbox.2 j
          · simpa using ht1
      · -- The same last-coordinate split now uses the even ambient indexing family.
        rw [Set.mem_iInter]
        intro T
        rcases hxslice with ⟨-, hoddSlice, hevenSlice⟩
        by_cases hlast : Fin.last n ∈ T.1
        · have hsplit :
              insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
            (prefixFinset_last_split T.1).2 hlast
          have hprefixOdd : Odd (prefixFinset T.1).card :=
            odd_prefixFinset_card_of_even_last_mem T.2 hlast
          have hprefix :
              (prefixFinset T.1).sum x - (Finset.univ \ prefixFinset T.1).sum x ≤
                ((prefixFinset T.1).card : ℝ) - t :=
            hoddSlice (prefixFinset T.1) hprefixOdd
          rw [← hsplit]
          exact (odd_set_inequality_snoc_t_rewrites (prefixFinset T.1) x t).2.mpr hprefix
        · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
            (prefixFinset_last_split T.1).1 hlast
          have hprefixEven : Even (prefixFinset T.1).card :=
            even_prefixFinset_card_of_even_last_not_mem T.2 hlast
          have hprefix :
              (prefixFinset T.1).sum x - (Finset.univ \ prefixFinset T.1).sum x ≤
                ((prefixFinset T.1).card : ℝ) - 1 + t :=
            hevenSlice (prefixFinset T.1) hprefixEven
          rw [← hsplit]
          exact (odd_set_inequality_snoc_t_rewrites (prefixFinset T.1) x t).1.mpr hprefix

/-- On the exact `snoc 0` boundary slice, the odd-set inequality indexed
by a `castSucc` subset is exactly the prefix inequality. -/
private lemma odd_set_inequality_castSuccFinset_snoc_zero_iff {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → ℝ) :
    odd_set_inequality (S.map Fin.castSuccEmb) (Fin.snoc x 0) ↔ odd_set_inequality S x := by
  simpa [odd_set_inequality] using (odd_set_inequality_snoc_t_rewrites S x 0).1

/-- On the exact `snoc 1` boundary slice, the odd-set inequality indexed
by an inserted-last subset is exactly the prefix inequality. -/
private lemma odd_set_inequality_insert_last_castSuccFinset_snoc_one_iff {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → ℝ) :
    odd_set_inequality (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x 1) ↔
      odd_set_inequality S x := by
  simpa [odd_set_inequality] using (odd_set_inequality_snoc_t_rewrites S x 1).2

/-- When the last index belongs to the odd subset and the last coordinate
is `0`, the remaining inequality is the box upper bound on the prefix part. -/
private lemma odd_set_inequality_insert_last_castSuccFinset_snoc_zero_of_mem_box {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) (S : Finset (Fin n)) :
    odd_set_inequality (insert (Fin.last n) (S.map Fin.castSuccEmb)) (Fin.snoc x 0) := by
  apply (odd_set_inequality_snoc_t_rewrites S x 0).2.mpr
  simpa using odd_set_inequality_upper_bound_of_mem_box hx S

/-- When the last index is absent and the last coordinate is `1`, the
remaining inequality is again the box upper bound on the prefix part. -/
private lemma odd_set_inequality_castSuccFinset_snoc_one_of_mem_box {n : ℕ}
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) (S : Finset (Fin n)) :
    odd_set_inequality (S.map Fin.castSuccEmb) (Fin.snoc x 1) := by
  apply (odd_set_inequality_snoc_t_rewrites S x 1).1.mpr
  linarith [odd_set_inequality_upper_bound_of_mem_box hx S]

/-- A vector with last coordinate zero belongs to the odd-set polyhedron exactly when its
prefix belongs to the odd-set polyhedron. At last coordinate one, membership is equivalent
to the prefix belonging to the even-set polyhedron. -/
lemma odd_set_polyhedron_snoc_slices {n : ℕ} {x : Fin n → ℝ} :
    (Fin.snoc x 0 ∈ odd_set_polyhedron (n + 1) ↔ x ∈ odd_set_polyhedron n) ∧
      (Fin.snoc x 1 ∈ odd_set_polyhedron (n + 1) ↔ x ∈ even_set_polyhedron n) := by
  constructor
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_zero_mem_box_iff).1 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro S
      -- Test the odd inequality on the exact `castSucc` lift of the prefix subset.
      have hcast :
          odd_set_inequality (S.1.map Fin.castSuccEmb) (Fin.snoc x 0) := by
        have hcastOdd : Odd (S.1.map Fin.castSuccEmb).card := by
          simpa [Finset.card_map] using S.2
        exact (Set.mem_iInter.mp hineq) ⟨(S.1.map Fin.castSuccEmb), hcastOdd⟩
      exact (odd_set_inequality_castSuccFinset_snoc_zero_iff S.1 x).1 hcast
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_zero_mem_box_iff).2 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro T
      -- Split on whether the odd indexing set uses the last coordinate.
      by_cases hlast : Fin.last n ∈ T.1
      · have hsplit :
            insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).2 hlast
        rw [← hsplit]
        exact odd_set_inequality_insert_last_castSuccFinset_snoc_zero_of_mem_box hbox
          (prefixFinset T.1)
      · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).1 hlast
        have hprefixOdd : Odd (prefixFinset T.1).card :=
          odd_prefixFinset_card_of_odd_last_not_mem T.2 hlast
        have hprefix :
            odd_set_inequality (prefixFinset T.1) x := by
          exact (Set.mem_iInter.mp hineq) ⟨prefixFinset T.1, hprefixOdd⟩
        rw [← hsplit]
        exact (odd_set_inequality_castSuccFinset_snoc_zero_iff (prefixFinset T.1) x).2 hprefix
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_one_mem_box_iff).1 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro S
      -- Test the odd inequality on the exact inserted-last lift of the prefix subset.
      have hinsertOdd :
          Odd (insert (Fin.last n) (S.1.map Fin.castSuccEmb)).card := by
        simpa [Finset.card_insert_of_notMem, Finset.card_map,
          last_not_mem_castSuccFinset] using S.2.add_one
      have hinsert :
          odd_set_inequality (insert (Fin.last n) (S.1.map Fin.castSuccEmb)) (Fin.snoc x 1) := by
        exact (Set.mem_iInter.mp hineq) ⟨insert (Fin.last n) (S.1.map Fin.castSuccEmb), hinsertOdd⟩
      exact (odd_set_inequality_insert_last_castSuccFinset_snoc_one_iff S.1 x).1 hinsert
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_one_mem_box_iff).2 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro T
      -- Split on whether the odd indexing set uses the last coordinate.
      by_cases hlast : Fin.last n ∈ T.1
      · have hsplit :
            insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).2 hlast
        have hprefixEven : Even (prefixFinset T.1).card :=
          even_prefixFinset_card_of_odd_last_mem T.2 hlast
        have hprefix :
            odd_set_inequality (prefixFinset T.1) x := by
          exact (Set.mem_iInter.mp hineq) ⟨prefixFinset T.1, hprefixEven⟩
        rw [← hsplit]
        exact
          (odd_set_inequality_insert_last_castSuccFinset_snoc_one_iff (prefixFinset T.1) x).2
            hprefix
      · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).1 hlast
        rw [← hsplit]
        exact odd_set_inequality_castSuccFinset_snoc_one_of_mem_box hbox (prefixFinset T.1)

/-- A vector with last coordinate zero belongs to the even-set polyhedron exactly when its
prefix belongs to the even-set polyhedron. At last coordinate one, membership is equivalent
to the prefix belonging to the odd-set polyhedron. -/
lemma even_set_polyhedron_snoc_slices {n : ℕ} {x : Fin n → ℝ} :
    (Fin.snoc x 0 ∈ even_set_polyhedron (n + 1) ↔ x ∈ even_set_polyhedron n) ∧
      (Fin.snoc x 1 ∈ even_set_polyhedron (n + 1) ↔ x ∈ odd_set_polyhedron n) := by
  constructor
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_zero_mem_box_iff).1 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro S
      -- Test the even-indexed inequality on the exact `castSucc` lift of the prefix subset.
      have hcast :
          odd_set_inequality (S.1.map Fin.castSuccEmb) (Fin.snoc x 0) := by
        have hcastEven : Even (S.1.map Fin.castSuccEmb).card := by
          simpa [Finset.card_map] using S.2
        exact (Set.mem_iInter.mp hineq) ⟨(S.1.map Fin.castSuccEmb), hcastEven⟩
      exact (odd_set_inequality_castSuccFinset_snoc_zero_iff S.1 x).1 hcast
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_zero_mem_box_iff).2 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro T
      -- Split on whether the even indexing set uses the last coordinate.
      by_cases hlast : Fin.last n ∈ T.1
      · have hsplit :
            insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).2 hlast
        rw [← hsplit]
        exact odd_set_inequality_insert_last_castSuccFinset_snoc_zero_of_mem_box hbox
          (prefixFinset T.1)
      · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).1 hlast
        have hprefixEven : Even (prefixFinset T.1).card :=
          even_prefixFinset_card_of_even_last_not_mem T.2 hlast
        have hprefix :
            odd_set_inequality (prefixFinset T.1) x := by
          exact (Set.mem_iInter.mp hineq) ⟨prefixFinset T.1, hprefixEven⟩
        rw [← hsplit]
        exact (odd_set_inequality_castSuccFinset_snoc_zero_iff (prefixFinset T.1) x).2 hprefix
  · constructor
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_one_mem_box_iff).1 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro S
      -- Test the even-indexed inequality on the exact inserted-last lift of the prefix subset.
      have hinsertEven :
          Even (insert (Fin.last n) (S.1.map Fin.castSuccEmb)).card := by
        simpa [Finset.card_insert_of_notMem, Finset.card_map,
          last_not_mem_castSuccFinset] using S.2.add_one
      have hinsert :
          odd_set_inequality (insert (Fin.last n) (S.1.map Fin.castSuccEmb)) (Fin.snoc x 1) := by
        exact (Set.mem_iInter.mp hineq) ⟨insert (Fin.last n) (S.1.map Fin.castSuccEmb), hinsertEven⟩
      exact (odd_set_inequality_insert_last_castSuccFinset_snoc_one_iff S.1 x).1 hinsert
    · intro hx
      rcases hx with ⟨hbox, hineq⟩
      refine ⟨(snoc_one_mem_box_iff).2 hbox, ?_⟩
      rw [Set.mem_iInter]
      intro T
      -- Split on whether the even indexing set uses the last coordinate.
      by_cases hlast : Fin.last n ∈ T.1
      · have hsplit :
            insert (Fin.last n) ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).2 hlast
        have hprefixOdd : Odd (prefixFinset T.1).card :=
          odd_prefixFinset_card_of_even_last_mem T.2 hlast
        have hprefix :
            odd_set_inequality (prefixFinset T.1) x := by
          exact (Set.mem_iInter.mp hineq) ⟨prefixFinset T.1, hprefixOdd⟩
        rw [← hsplit]
        exact
          (odd_set_inequality_insert_last_castSuccFinset_snoc_one_iff (prefixFinset T.1) x).2
            hprefix
      · have hsplit : ((prefixFinset T.1).map Fin.castSuccEmb) = T.1 :=
          (prefixFinset_last_split T.1).1 hlast
        rw [← hsplit]
        exact odd_set_inequality_castSuccFinset_snoc_one_of_mem_box hbox (prefixFinset T.1)

/-- The two odd/even boundary slices already lie in the ambient odd
polyhedron, so their convex hull is contained in that polyhedron. -/
lemma odd_set_polyhedron_contains_convexHull_snoc_slices (n : ℕ) :
    convexHull ℝ
        (((fun x : Fin n → ℝ ↦ Fin.snoc x 0) '' odd_set_polyhedron n) ∪
          ((fun x : Fin n → ℝ ↦ Fin.snoc x 1) '' even_set_polyhedron n)) ⊆
      odd_set_polyhedron (n + 1) := by
  -- The slice equivalences identify each boundary branch with a subset of the target polyhedron,
  -- and convexity then closes the hull containment.
  refine convexHull_min ?_ (convex_odd_set_polyhedron (n + 1))
  rintro y (hy | hy)
  · rcases hy with ⟨x, hx, rfl⟩
    exact (odd_set_polyhedron_snoc_slices (x := x)).1.2 hx
  · rcases hy with ⟨x, hx, rfl⟩
    exact (odd_set_polyhedron_snoc_slices (x := x)).2.2 hx

/-- The two even/odd boundary slices already lie in the ambient even
polyhedron, so their convex hull is contained in that companion polyhedron. -/
lemma even_set_polyhedron_contains_convexHull_snoc_slices (n : ℕ) :
    convexHull ℝ
        (((fun x : Fin n → ℝ ↦ Fin.snoc x 0) '' even_set_polyhedron n) ∪
          ((fun x : Fin n → ℝ ↦ Fin.snoc x 1) '' odd_set_polyhedron n)) ⊆
      even_set_polyhedron (n + 1) := by
  -- This is the even-parity companion of the previous hull-containment statement.
  refine convexHull_min ?_ (convex_even_set_polyhedron (n + 1))
  rintro y (hy | hy)
  · rcases hy with ⟨x, hx, rfl⟩
    exact (even_set_polyhedron_snoc_slices (x := x)).1.2 hx
  · rcases hy with ⟨x, hx, rfl⟩
    exact (even_set_polyhedron_snoc_slices (x := x)).2.2 hx

/-- Finite sums distribute over the weighted prefix combinations used in
the fixed-slice decomposition. -/
private lemma sum_weighted_prefix_combination {n : ℕ} (S : Finset (Fin n))
    (x0 x1 : Fin n → ℝ) (t : ℝ) :
    S.sum ((1 - t) • x0 + t • x1) = (1 - t) * S.sum x0 + t * S.sum x1 := by
  -- Expand the pointwise weighted sum and distribute the finite sum over the two branches.
  simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- The odd-set left-hand side of a weighted prefix combination splits
into the corresponding weighted odd-set left-hand sides. -/
lemma odd_set_left_side_weighted_combination {n : ℕ} (S : Finset (Fin n))
    (x0 x1 : Fin n → ℝ) (t : ℝ) :
    S.sum ((1 - t) • x0 + t • x1) - (Finset.univ \ S).sum ((1 - t) • x0 + t • x1) =
      (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) +
        t * (S.sum x1 - (Finset.univ \ S).sum x1) := by
  -- Rewrite both sums through the same weighted-sum formula, then collect the two row terms.
  rw [sum_weighted_prefix_combination, sum_weighted_prefix_combination]
  ring

/-- For `t ∈ [0, 1]`, combining an odd-set polyhedron point with weight `1 - t` and an
even-set polyhedron point with weight `t` gives a point in the normalized odd prefix slice
at height `t`. -/
lemma weighted_combination_subset_odd_prefix_slice (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    {x | ∃ x0 ∈ odd_set_polyhedron n, ∃ x1 ∈ even_set_polyhedron n,
      x = (1 - t) • x0 + t • x1} ⊆ odd_prefix_slice n t := by
  intro x hx
  rcases hx with ⟨x0, hx0, x1, hx1, rfl⟩
  rcases hx0 with ⟨hx0_box, hx0_ineq⟩
  rcases hx1 with ⟨hx1_box, hx1_ineq⟩
  refine ⟨?_, ?_, ?_⟩
  · -- The unit box is convex, so it contains the weighted combination of the two endpoint
    -- witnesses.
    constructor
    · intro i
      have hx0i : 0 ≤ x0 i := hx0_box.1 i
      have hx1i : 0 ≤ x1 i := hx1_box.1 i
      have h_one_sub : 0 ≤ 1 - t := by linarith
      have h0 : 0 ≤ (1 - t) * x0 i := mul_nonneg h_one_sub hx0i
      have h1 : 0 ≤ t * x1 i := mul_nonneg ht0 hx1i
      simpa [Pi.smul_apply] using add_nonneg h0 h1
    · intro i
      have hx0i : x0 i ≤ 1 := hx0_box.2 i
      have hx1i : x1 i ≤ 1 := hx1_box.2 i
      have h_one_sub : 0 ≤ 1 - t := by linarith
      have h0 : (1 - t) * x0 i ≤ 1 - t := by
        simpa using mul_le_mul_of_nonneg_left hx0i h_one_sub
      have h1 : t * x1 i ≤ t := by
        simpa using mul_le_mul_of_nonneg_left hx1i ht0
      have hsum : (1 - t) * x0 i + t * x1 i ≤ (1 - t) + t := add_le_add h0 h1
      simpa [Pi.smul_apply] using hsum.trans_eq (by ring)
  · intro S hSodd
    -- On odd subsets, the odd endpoint contributes the sharp bound and the even endpoint
    -- contributes only the weak box bound.
    have h0 :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx0_ineq) ⟨S, hSodd⟩
    have h1 :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx1_box S
    have h0_scaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤ (1 - t) * ((S.card : ℝ) - 1) := by
      have h_one_sub : 0 ≤ 1 - t := by linarith
      exact mul_le_mul_of_nonneg_left h0 h_one_sub
    have h1_scaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤ t * (S.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left h1 ht0
    calc
      S.sum ((1 - t) • x0 + t • x1) - (Finset.univ \ S).sum ((1 - t) • x0 + t • x1) =
          (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) +
            t * (S.sum x1 - (Finset.univ \ S).sum x1) := by
              simpa using odd_set_left_side_weighted_combination S x0 x1 t
      _ ≤ (1 - t) * ((S.card : ℝ) - 1) + t * (S.card : ℝ) := add_le_add h0_scaled h1_scaled
      _ = (S.card : ℝ) - 1 + t := by ring
  · intro S hSeven
    -- On even subsets, the roles of the sharp and weak bounds are swapped.
    have h0 :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx0_box S
    have h1 :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx1_ineq) ⟨S, hSeven⟩
    have h0_scaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤ (1 - t) * (S.card : ℝ) := by
      have h_one_sub : 0 ≤ 1 - t := by linarith
      exact mul_le_mul_of_nonneg_left h0 h_one_sub
    have h1_scaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤ t * ((S.card : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left h1 ht0
    calc
      S.sum ((1 - t) • x0 + t • x1) - (Finset.univ \ S).sum ((1 - t) • x0 + t • x1) =
          (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) +
            t * (S.sum x1 - (Finset.univ \ S).sum x1) := by
              simpa using odd_set_left_side_weighted_combination S x0 x1 t
      _ ≤ (1 - t) * (S.card : ℝ) + t * ((S.card : ℝ) - 1) := add_le_add h0_scaled h1_scaled
      _ = (S.card : ℝ) - t := by ring

/-- For `t ∈ [0, 1]`, combining an even-set polyhedron point with weight `1 - t` and an
odd-set polyhedron point with weight `t` gives a point in the normalized even prefix slice
at height `t`. -/
lemma weighted_combination_subset_even_prefix_slice (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    {x | ∃ x0 ∈ even_set_polyhedron n, ∃ x1 ∈ odd_set_polyhedron n,
      x = (1 - t) • x0 + t • x1} ⊆ even_prefix_slice n t := by
  intro x hx
  rcases hx with ⟨x0, hx0, x1, hx1, rfl⟩
  rcases hx0 with ⟨hx0_box, hx0_ineq⟩
  rcases hx1 with ⟨hx1_box, hx1_ineq⟩
  refine ⟨?_, ?_, ?_⟩
  · -- The same convex-box argument works for the parity-swapped slice.
    constructor
    · intro i
      have hx0i : 0 ≤ x0 i := hx0_box.1 i
      have hx1i : 0 ≤ x1 i := hx1_box.1 i
      have h_one_sub : 0 ≤ 1 - t := by linarith
      have h0 : 0 ≤ (1 - t) * x0 i := mul_nonneg h_one_sub hx0i
      have h1 : 0 ≤ t * x1 i := mul_nonneg ht0 hx1i
      simpa [Pi.smul_apply] using add_nonneg h0 h1
    · intro i
      have hx0i : x0 i ≤ 1 := hx0_box.2 i
      have hx1i : x1 i ≤ 1 := hx1_box.2 i
      have h_one_sub : 0 ≤ 1 - t := by linarith
      have h0 : (1 - t) * x0 i ≤ 1 - t := by
        simpa using mul_le_mul_of_nonneg_left hx0i h_one_sub
      have h1 : t * x1 i ≤ t := by
        simpa using mul_le_mul_of_nonneg_left hx1i ht0
      have hsum : (1 - t) * x0 i + t * x1 i ≤ (1 - t) + t := add_le_add h0 h1
      simpa [Pi.smul_apply] using hsum.trans_eq (by ring)
  · intro S hSodd
    -- For the even slice, odd subsets use the weak bound on the even endpoint and the sharp bound
    -- on the odd endpoint.
    have h0 :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx0_box S
    have h1 :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx1_ineq) ⟨S, hSodd⟩
    have h0_scaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤ (1 - t) * (S.card : ℝ) := by
      have h_one_sub : 0 ≤ 1 - t := by linarith
      exact mul_le_mul_of_nonneg_left h0 h_one_sub
    have h1_scaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤ t * ((S.card : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left h1 ht0
    calc
      S.sum ((1 - t) • x0 + t • x1) - (Finset.univ \ S).sum ((1 - t) • x0 + t • x1) =
          (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) +
            t * (S.sum x1 - (Finset.univ \ S).sum x1) := by
              simpa using odd_set_left_side_weighted_combination S x0 x1 t
      _ ≤ (1 - t) * (S.card : ℝ) + t * ((S.card : ℝ) - 1) := add_le_add h0_scaled h1_scaled
      _ = (S.card : ℝ) - t := by ring
  · intro S hSeven
    -- On even subsets, the even endpoint contributes the sharp bound and the odd endpoint only
    -- the weak box bound.
    have h0 :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx0_ineq) ⟨S, hSeven⟩
    have h1 :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx1_box S
    have h0_scaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤ (1 - t) * ((S.card : ℝ) - 1) := by
      have h_one_sub : 0 ≤ 1 - t := by linarith
      exact mul_le_mul_of_nonneg_left h0 h_one_sub
    have h1_scaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤ t * (S.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left h1 ht0
    calc
      S.sum ((1 - t) • x0 + t • x1) - (Finset.univ \ S).sum ((1 - t) • x0 + t • x1) =
          (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) +
            t * (S.sum x1 - (Finset.univ \ S).sum x1) := by
              simpa using odd_set_left_side_weighted_combination S x0 x1 t
      _ ≤ (1 - t) * ((S.card : ℝ) - 1) + t * (S.card : ℝ) := add_le_add h0_scaled h1_scaled
      _ = (S.card : ℝ) - 1 + t := by ring

/-- The boundary slices `t = 0, 1` are exactly the prefix odd/even
polyhedra obtained from the corresponding `Fin.snoc` boundary points. -/
lemma prefix_slice_endpoint_eq_parity_polyhedron (n : ℕ) :
    (odd_prefix_slice n 0 = odd_set_polyhedron n) ∧
      (odd_prefix_slice n 1 = even_set_polyhedron n) ∧
      (even_prefix_slice n 0 = even_set_polyhedron n) ∧
      (even_prefix_slice n 1 = odd_set_polyhedron n) := by
  constructor
  · ext x
    -- Route correction: the degenerate parameters are handled by the exact `Fin.snoc` boundary
    -- slice equivalences, so the later weighted-combination lemmas only need the interior case.
    have hslice :
        Fin.snoc x 0 ∈ odd_set_polyhedron (n + 1) ↔ x ∈ odd_prefix_slice n 0 := by
      simpa using (snoc_mem_parity_polyhedron_iff_prefix_slice x 0).1
    exact hslice.symm.trans (odd_set_polyhedron_snoc_slices (x := x)).1
  constructor
  · ext x
    -- The `t = 1` odd slice is the `snoc 1` branch of the odd ambient polyhedron.
    have hslice :
        Fin.snoc x 1 ∈ odd_set_polyhedron (n + 1) ↔ x ∈ odd_prefix_slice n 1 := by
      simpa using (snoc_mem_parity_polyhedron_iff_prefix_slice x 1).1
    exact hslice.symm.trans (odd_set_polyhedron_snoc_slices (x := x)).2
  constructor
  · ext x
    -- The `t = 0` even slice is the `snoc 0` branch of the even ambient polyhedron.
    have hslice :
        Fin.snoc x 0 ∈ even_set_polyhedron (n + 1) ↔ x ∈ even_prefix_slice n 0 := by
      simpa using (snoc_mem_parity_polyhedron_iff_prefix_slice x 0).2
    exact hslice.symm.trans (even_set_polyhedron_snoc_slices (x := x)).1
  · ext x
    -- The `t = 1` even slice is the `snoc 1` branch of the even ambient polyhedron.
    have hslice :
        Fin.snoc x 1 ∈ even_set_polyhedron (n + 1) ↔ x ∈ even_prefix_slice n 1 := by
      simpa using (snoc_mem_parity_polyhedron_iff_prefix_slice x 1).2
    exact hslice.symm.trans (even_set_polyhedron_snoc_slices (x := x)).2

/-- Scaling a prefix vector scales the odd-set left-hand side by the
same scalar. -/
lemma odd_set_left_side_smul {n : ℕ} (S : Finset (Fin n)) (a : ℝ) (x : Fin n → ℝ) :
    S.sum (a • x) - (Finset.univ \ S).sum (a • x) =
      a * (S.sum x - (Finset.univ \ S).sum x) := by
  -- Expand the pointwise scalar multiplication inside each sum and factor out the common scalar.
  calc
    S.sum (a • x) - (Finset.univ \ S).sum (a • x) =
        (∑ i ∈ S, a * x i) - ∑ i ∈ (Finset.univ \ S), a * x i := by
          simp [Pi.smul_apply, smul_eq_mul]
    _ = a * S.sum x - a * (Finset.univ \ S).sum x := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = a * (S.sum x - (Finset.univ \ S).sum x) := by
          ring

/-- The odd-set left-hand side is additive in the underlying vector. -/
lemma odd_set_left_side_add {n : ℕ} (S : Finset (Fin n)) (x0 x1 : Fin n → ℝ) :
    S.sum (x0 + x1) - (Finset.univ \ S).sum (x0 + x1) =
      (S.sum x0 - (Finset.univ \ S).sum x0) +
        (S.sum x1 - (Finset.univ \ S).sum x1) := by
  -- Expand both finite sums through pointwise addition and then regroup the four terms.
  simp [Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Dividing a positively scaled odd endpoint witness by its weight
recovers a point of the odd endpoint polyhedron. -/
lemma scaled_mem_odd_set_polyhedron_of_positive_weight {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {y : Fin n → ℝ}
    (hy_lower : ∀ i, 0 ≤ y i)
    (hy_upper : ∀ i, y i ≤ δ)
    (hy_odd :
      ∀ S : Finset (Fin n), Odd S.card →
        S.sum y - (Finset.univ \ S).sum y ≤ δ * ((S.card : ℝ) - 1)) :
    δ⁻¹ • y ∈ odd_set_polyhedron n := by
  refine ⟨?_, ?_⟩
  · -- Divide the scaled box constraints by the positive weight `δ`.
    constructor
    · intro i
      have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
      simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hδinv_nonneg (hy_lower i)
    · intro i
      have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
      have hmul : δ⁻¹ * y i ≤ δ⁻¹ * δ := by
        exact mul_le_mul_of_nonneg_left (hy_upper i) hδinv_nonneg
      simpa [Pi.smul_apply, smul_eq_mul, hδ.ne', inv_mul_cancel₀] using hmul
  · -- Once the slice is split into scaled endpoint systems, each odd-set
    -- row is rescaled separately instead of trying to normalize the full interpolated system at
    -- once.
    rw [Set.mem_iInter]
    intro S
    have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    have hscaled :
        δ⁻¹ * (S.1.sum y - (Finset.univ \ S.1).sum y) ≤
          δ⁻¹ * (δ * ((S.1.card : ℝ) - 1)) := by
      exact mul_le_mul_of_nonneg_left (hy_odd S.1 S.2) hδinv_nonneg
    calc
      S.1.sum (δ⁻¹ • y) - (Finset.univ \ S.1).sum (δ⁻¹ • y) =
          δ⁻¹ * (S.1.sum y - (Finset.univ \ S.1).sum y) := by
            simpa using odd_set_left_side_smul S.1 δ⁻¹ y
      _ ≤ δ⁻¹ * (δ * ((S.1.card : ℝ) - 1)) := hscaled
      _ = (S.1.card : ℝ) - 1 := by
            rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]

/-- Dividing a positively scaled even endpoint witness by its weight
recovers a point of the even endpoint polyhedron. -/
lemma scaled_mem_even_set_polyhedron_of_positive_weight {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ) {y : Fin n → ℝ}
    (hy_lower : ∀ i, 0 ≤ y i)
    (hy_upper : ∀ i, y i ≤ δ)
    (hy_even :
      ∀ S : Finset (Fin n), Even S.card →
        S.sum y - (Finset.univ \ S).sum y ≤ δ * ((S.card : ℝ) - 1)) :
    δ⁻¹ • y ∈ even_set_polyhedron n := by
  refine ⟨?_, ?_⟩
  · -- The scaled even endpoint system has the same box normalization as the odd one.
    constructor
    · intro i
      have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
      simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hδinv_nonneg (hy_lower i)
    · intro i
      have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
      have hmul : δ⁻¹ * y i ≤ δ⁻¹ * δ := by
        exact mul_le_mul_of_nonneg_left (hy_upper i) hδinv_nonneg
      simpa [Pi.smul_apply, smul_eq_mul, hδ.ne', inv_mul_cancel₀] using hmul
  · -- The parity-swapped endpoint system rescales in the same one-row-at-a-time way.
    rw [Set.mem_iInter]
    intro S
    have hδinv_nonneg : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
    have hscaled :
        δ⁻¹ * (S.1.sum y - (Finset.univ \ S.1).sum y) ≤
          δ⁻¹ * (δ * ((S.1.card : ℝ) - 1)) := by
      exact mul_le_mul_of_nonneg_left (hy_even S.1 S.2) hδinv_nonneg
    calc
      S.1.sum (δ⁻¹ • y) - (Finset.univ \ S.1).sum (δ⁻¹ • y) =
          δ⁻¹ * (S.1.sum y - (Finset.univ \ S.1).sum y) := by
            simpa using odd_set_left_side_smul S.1 δ⁻¹ y
      _ ≤ δ⁻¹ * (δ * ((S.1.card : ℝ) - 1)) := hscaled
      _ = (S.1.card : ℝ) - 1 := by
            rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]

/-- For `t ∈ [0, 1]`, scaling an odd-set polyhedron point by `1 - t` and an even-set
polyhedron point by `t` splits their weighted combination into nonnegative summands
with coordinate caps `1 - t` and `t` that satisfy the four scaled row families. -/
lemma weightedParityEndpointsToScaledOddEvenSplit {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x x0 x1 : Fin n → ℝ}
    (hx0 : x0 ∈ odd_set_polyhedron n) (hx1 : x1 ∈ even_set_polyhedron n)
    (hx : x = (1 - t) • x0 + t • x1) :
    ∃ y0 y1,
      x = y0 + y1 ∧
      (∀ i, 0 ≤ y0 i) ∧
      (∀ i, y0 i ≤ 1 - t) ∧
      (∀ i, 0 ≤ y1 i) ∧
      (∀ i, y1 i ≤ t) ∧
      (∀ S : Finset (Fin n), Odd S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * ((S.card : ℝ) - 1)) ∧
      (∀ S : Finset (Fin n), Even S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * (S.card : ℝ)) ∧
      (∀ S : Finset (Fin n), Odd S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * (S.card : ℝ)) ∧
      (∀ S : Finset (Fin n), Even S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * ((S.card : ℝ) - 1)) := by
  rcases hx0 with ⟨hx0_box, hx0_ineq⟩
  rcases hx1 with ⟨hx1_box, hx1_ineq⟩
  refine ⟨(1 - t) • x0, t • x1, ?_⟩
  have h_one_sub : 0 ≤ 1 - t := by
    linarith
  refine ⟨by simp [hx], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    -- The odd endpoint box rescales coordinatewise by the nonnegative factor `1 - t`.
    have hx0i : 0 ≤ x0 i := hx0_box.1 i
    simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg h_one_sub hx0i
  · intro i
    -- The upper odd endpoint box bound rescales to the target upper bound `1 - t`.
    have hx0i : x0 i ≤ 1 := hx0_box.2 i
    simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left hx0i h_one_sub
  · intro i
    -- The even endpoint box rescales coordinatewise by the nonnegative factor `t`.
    have hx1i : 0 ≤ x1 i := hx1_box.1 i
    simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg ht0 hx1i
  · intro i
    -- The upper even endpoint box bound rescales to the target upper bound `t`.
    have hx1i : x1 i ≤ 1 := hx1_box.2 i
    simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left hx1i ht0
  · intro S hSodd
    -- On odd rows, the odd endpoint contributes its sharp bound after scaling by `1 - t`.
    have hrow :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx0_ineq) ⟨S, hSodd⟩
    have hscaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤
          (1 - t) * ((S.card : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left hrow h_one_sub
    simpa using (odd_set_left_side_smul S (1 - t) x0).trans_le hscaled
  · intro S hSeven
    -- On even rows, the odd endpoint only needs the weak box bound before scaling.
    have hrow :
        S.sum x0 - (Finset.univ \ S).sum x0 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx0_box S
    have hscaled :
        (1 - t) * (S.sum x0 - (Finset.univ \ S).sum x0) ≤
          (1 - t) * (S.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left hrow h_one_sub
    simpa using (odd_set_left_side_smul S (1 - t) x0).trans_le hscaled
  · intro S hSodd
    -- On odd rows, the even endpoint again only needs the weak box bound before scaling.
    have hrow :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ S.card := by
      exact odd_set_inequality_upper_bound_of_mem_box hx1_box S
    have hscaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤ t * (S.card : ℝ) := by
      exact mul_le_mul_of_nonneg_left hrow ht0
    simpa using (odd_set_left_side_smul S t x1).trans_le hscaled
  · intro S hSeven
    -- On even rows, the even endpoint contributes its sharp bound after scaling by `t`.
    have hrow :
        S.sum x1 - (Finset.univ \ S).sum x1 ≤ (S.card : ℝ) - 1 := by
      exact (Set.mem_iInter.mp hx1_ineq) ⟨S, hSeven⟩
    have hscaled :
        t * (S.sum x1 - (Finset.univ \ S).sum x1) ≤
          t * ((S.card : ℝ) - 1) := by
      exact mul_le_mul_of_nonneg_left hrow ht0
    simpa using (odd_set_left_side_smul S t x1).trans_le hscaled

/-- Once the odd interior slice is decomposed into scaled odd/even
endpoint systems, rescaling the two parts gives the weighted endpoint witnesses. -/
lemma scaled_odd_even_split_to_weighted_combination {n : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {x y0 y1 : Fin n → ℝ}
    (hsum : x = y0 + y1)
    (hy0_lower : ∀ i, 0 ≤ y0 i)
    (hy0_upper : ∀ i, y0 i ≤ 1 - t)
    (hy1_lower : ∀ i, 0 ≤ y1 i)
    (hy1_upper : ∀ i, y1 i ≤ t)
    (hy0_odd :
      ∀ S : Finset (Fin n), Odd S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * ((S.card : ℝ) - 1))
    (_hy0_even :
      ∀ S : Finset (Fin n), Even S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * (S.card : ℝ))
    (_hy1_odd :
      ∀ S : Finset (Fin n), Odd S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * (S.card : ℝ))
    (hy1_even :
      ∀ S : Finset (Fin n), Even S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * ((S.card : ℝ) - 1)) :
    ∃ x0 ∈ odd_set_polyhedron n, ∃ x1 ∈ even_set_polyhedron n,
      x = (1 - t) • x0 + t • x1 := by
  let x0 : Fin n → ℝ := (1 - t)⁻¹ • y0
  let x1 : Fin n → ℝ := t⁻¹ • y1
  have h_one_sub : 0 < 1 - t := by
    linarith
  have hx0 : x0 ∈ odd_set_polyhedron n := by
    -- Normalize the scaled odd endpoint constraints by dividing through by `1 - t`.
    exact
      scaled_mem_odd_set_polyhedron_of_positive_weight h_one_sub hy0_lower hy0_upper hy0_odd
  have hx1 : x1 ∈ even_set_polyhedron n := by
    -- Normalize the scaled even endpoint constraints by dividing through by `t`.
    exact scaled_mem_even_set_polyhedron_of_positive_weight ht0 hy1_lower hy1_upper hy1_even
  refine ⟨x0, hx0, x1, hx1, ?_⟩
  -- Reassemble the two normalized endpoint witnesses into the original weighted combination.
  calc
    x = y0 + y1 := hsum
    _ = (1 - t) • x0 + t • x1 := by
          ext i
          -- Cancel each positive scaling factor against its inverse one coordinate at a time.
          have hy0' : y0 i = (1 - t) * x0 i := by
            calc
              y0 i = 1 * y0 i := by ring
              _ = ((1 - t) * (1 - t)⁻¹) * y0 i := by
                    rw [mul_inv_cancel₀ h_one_sub.ne']
              _ = (1 - t) * x0 i := by
                    simp [x0, Pi.smul_apply, smul_eq_mul, mul_assoc]
          have hy1' : y1 i = t * x1 i := by
            calc
              y1 i = 1 * y1 i := by ring
              _ = (t * t⁻¹) * y1 i := by
                    rw [mul_inv_cancel₀ ht0.ne']
              _ = t * x1 i := by
                    simp [x1, Pi.smul_apply, smul_eq_mul, mul_assoc]
          calc
            y0 i + y1 i = (1 - t) * x0 i + t * x1 i := by rw [hy0', hy1']
            _ = ((1 - t) • x0 + t • x1) i := by
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The parity-swapped scaled split for the even interior slice also
rescales to weighted endpoint witnesses. -/
lemma scaled_even_odd_split_to_weighted_combination {n : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) {x y0 y1 : Fin n → ℝ}
    (hsum : x = y0 + y1)
    (hy0_lower : ∀ i, 0 ≤ y0 i)
    (hy0_upper : ∀ i, y0 i ≤ 1 - t)
    (hy1_lower : ∀ i, 0 ≤ y1 i)
    (hy1_upper : ∀ i, y1 i ≤ t)
    (_hy0_odd :
      ∀ S : Finset (Fin n), Odd S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * (S.card : ℝ))
    (hy0_even :
      ∀ S : Finset (Fin n), Even S.card →
        S.sum y0 - (Finset.univ \ S).sum y0 ≤ (1 - t) * ((S.card : ℝ) - 1))
    (hy1_odd :
      ∀ S : Finset (Fin n), Odd S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * ((S.card : ℝ) - 1))
    (_hy1_even :
      ∀ S : Finset (Fin n), Even S.card →
        S.sum y1 - (Finset.univ \ S).sum y1 ≤ t * (S.card : ℝ)) :
    ∃ x0 ∈ even_set_polyhedron n, ∃ x1 ∈ odd_set_polyhedron n,
    x = (1 - t) • x0 + t • x1 := by
  let x0 : Fin n → ℝ := (1 - t)⁻¹ • y0
  let x1 : Fin n → ℝ := t⁻¹ • y1
  have h_one_sub : 0 < 1 - t := by
    linarith
  have hx0 : x0 ∈ even_set_polyhedron n := by
    -- The even endpoint witness uses the parity-swapped scaled system for the `1 - t` block.
    exact
      scaled_mem_even_set_polyhedron_of_positive_weight h_one_sub hy0_lower hy0_upper hy0_even
  have hx1 : x1 ∈ odd_set_polyhedron n := by
    -- The odd endpoint witness uses the parity-swapped scaled system for the `t` block.
    exact scaled_mem_odd_set_polyhedron_of_positive_weight ht0 hy1_lower hy1_upper hy1_odd
  refine ⟨x0, hx0, x1, hx1, ?_⟩
  -- The reconstruction algebra is identical to the odd/even case above.
  calc
    x = y0 + y1 := hsum
    _ = (1 - t) • x0 + t • x1 := by
          ext i
          -- Cancel each positive scaling factor against its inverse one coordinate at a time.
          have hy0' : y0 i = (1 - t) * x0 i := by
            calc
              y0 i = 1 * y0 i := by ring
              _ = ((1 - t) * (1 - t)⁻¹) * y0 i := by
                    rw [mul_inv_cancel₀ h_one_sub.ne']
              _ = (1 - t) * x0 i := by
                    simp [x0, Pi.smul_apply, smul_eq_mul, mul_assoc]
          have hy1' : y1 i = t * x1 i := by
            calc
              y1 i = 1 * y1 i := by ring
              _ = (t * t⁻¹) * y1 i := by
                    rw [mul_inv_cancel₀ ht0.ne']
              _ = t * x1 i := by
                    simp [x1, Pi.smul_apply, smul_eq_mul, mul_assoc]
          calc
            y0 i + y1 i = (1 - t) * x0 i + t * x1 i := by rw [hy0', hy1']
            _ = ((1 - t) • x0 + t • x1) i := by
                  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Replacing `t` by `1 - t` swaps the odd and even fixed-slice
systems. -/
lemma even_prefix_slice_eq_odd_prefix_slice_one_sub (n : ℕ) (t : ℝ) :
    even_prefix_slice n t = odd_prefix_slice n (1 - t) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨hx_box, hx_odd, hx_even⟩
    refine ⟨hx_box, ?_, ?_⟩
    · intro S hSodd
      -- The odd-row bound in the even slice is exactly the odd-row bound in the odd slice at
      -- parameter `1 - t`.
      have hrow := hx_odd S hSodd
      linarith
    · intro S hSeven
      -- The even-row bound rewrites in the same way after substituting `1 - t`.
      have hrow := hx_even S hSeven
      linarith
  · intro hx
    rcases hx with ⟨hx_box, hx_odd, hx_even⟩
    refine ⟨hx_box, ?_, ?_⟩
    · intro S hSodd
      -- Reversing the substitution recovers the odd-row system of the even slice.
      have hrow := hx_odd S hSodd
      linarith
    · intro S hSeven
      -- Reversing the substitution also recovers the even-row system.
      have hrow := hx_even S hSeven
      linarith

/-- For a point in the unit box and a threshold `t ∈ [0,1]`, the coordinate excess above `t` and the
part capped at `t` sum to the point and lie in the boxes capped at `1 - t` and `t`, respectively. -/
lemma oddPrefixCappedSplitSpec {n : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    let y0 : Fin n → ℝ := fun i ↦ max (x i - t) 0
    let y1 : Fin n → ℝ := fun i ↦ min (x i) t
    x = y0 + y1 ∧
      (∀ i, 0 ≤ y0 i) ∧
      (∀ i, y0 i ≤ 1 - t) ∧
      (∀ i, 0 ≤ y1 i) ∧
      (∀ i, y1 i ≤ t) := by
  let y0 : Fin n → ℝ := fun i ↦ max (x i - t) 0
  let y1 : Fin n → ℝ := fun i ↦ min (x i) t
  rcases hx with ⟨hx_lower, hx_upper⟩
  have hsum : x = y0 + y1 := by
    -- Split each coordinate at the threshold `t`; above it the `y0` branch carries the excess and
    -- below it the `y1` branch carries the whole coordinate.
    ext i
    by_cases hxt : x i ≤ t
    · have hy0_eq : y0 i = 0 := by
        simp [y0, sub_nonpos.mpr hxt]
      have hy1_eq : y1 i = x i := by
        simp [y1, hxt]
      simp [Pi.add_apply, hy0_eq, hy1_eq]
    · have hxt' : t < x i := lt_of_not_ge hxt
      have hy0_eq : y0 i = x i - t := by
        simpa [y0] using max_eq_left (sub_nonneg.mpr hxt'.le)
      have hy1_eq : y1 i = t := by
        simp [y1, hxt'.le]
      have hx_split : x i = (x i - t) + t := by ring
      rw [Pi.add_apply, hy0_eq, hy1_eq]
      exact hx_split
  have hy0_lower : ∀ i, 0 ≤ y0 i := by
    -- The positive branch is a maximum with `0`, so it is nonnegative coordinatewise.
    intro i
    simp [y0]
  have hy0_upper : ∀ i, y0 i ≤ 1 - t := by
    -- The box bound `x i ≤ 1` forces the threshold excess to stay below `1 - t`.
    intro i
    have hsub : x i - t ≤ 1 - t := by
      have hx_upper_i : x i ≤ 1 := hx_upper i
      linarith
    have h_one_sub : 0 ≤ 1 - t := by
      linarith
    exact max_le_iff.mpr ⟨hsub, h_one_sub⟩
  have hy1_lower : ∀ i, 0 ≤ y1 i := by
    -- The lower box bound and `t ≥ 0` imply the minimum branch is still nonnegative.
    intro i
    simpa [y1] using (le_min (hx_lower i) ht0 : 0 ≤ min (x i) t)
  have hy1_upper : ∀ i, y1 i ≤ t := by
    -- The minimum branch is bounded above by the threshold by definition.
    intro i
    change min (x i) t ≤ t
    exact min_le_right (x i) t
  simpa [y0, y1] using
    (show x = y0 + y1 ∧
        (∀ i, 0 ≤ y0 i) ∧
        (∀ i, y0 i ≤ 1 - t) ∧
        (∀ i, 0 ≤ y1 i) ∧
        (∀ i, y1 i ≤ t) from
      ⟨hsum, hy0_lower, hy0_upper, hy1_lower, hy1_upper⟩)

/-- For `t ∈ [0, 1]`, every point of the unit box is the sum of two nonnegative vectors
with respective coordinate caps `1 - t` and `t`. -/
lemma existsCappedSplitOfMemBox {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin n → ℝ) 1) :
    ∃ y0 y1,
      x = y0 + y1 ∧
      (∀ i, 0 ≤ y0 i) ∧
      (∀ i, y0 i ≤ 1 - t) ∧
      (∀ i, 0 ≤ y1 i) ∧
      (∀ i, y1 i ≤ t) := by
  exact ⟨fun i ↦ max (x i - t) 0, fun i ↦ min (x i) t, oddPrefixCappedSplitSpec ht0 ht1 hx⟩

/-- At a height `0 ≤ t ≤ 1`, every point of the odd prefix slice is the sum
of two coordinatewise nonnegative vectors with respective coordinate caps
`1 - t` and `t`. -/
lemma existsScaledBoxSplitOfMemOddPrefixSlice {n : ℕ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {x : Fin n → ℝ}
    (hx : x ∈ odd_prefix_slice n t) :
    ∃ y0 y1,
      x = y0 + y1 ∧
      (∀ i, 0 ≤ y0 i) ∧
      (∀ i, y0 i ≤ 1 - t) ∧
      (∀ i, 0 ≤ y1 i) ∧
      (∀ i, y1 i ≤ t) := by
  -- Only the box component of the odd slice is needed for this setup lemma.
  exact existsCappedSplitOfMemBox ht0 ht1 hx.1

/-- A box with upper bound `δ` gives the weak odd-set row bound
`δ * |S|`. -/
lemma odd_set_inequality_upper_bound_of_mem_scaled_box {n : ℕ} {δ : ℝ}
    {x : Fin n → ℝ} (hx_lower : ∀ i, 0 ≤ x i) (hx_upper : ∀ i, x i ≤ δ)
    (S : Finset (Fin n)) :
    S.sum x - (Finset.univ \ S).sum x ≤ δ * S.card := by
  have hsum_le : S.sum x ≤ δ * S.card := by
    calc
      S.sum x ≤ S.sum (fun _ : Fin n ↦ δ) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hx_upper i
      _ = δ * S.card := by
        simp [mul_comm]
  have hcomp_nonneg : (0 : ℝ) ≤ (Finset.univ \ S).sum x := by
    exact Finset.sum_nonneg fun i hi ↦ hx_lower i
  linarith

end ReasLib.Optimization.IntegerProgramming
