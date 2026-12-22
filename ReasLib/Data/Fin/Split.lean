/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Ziyu Wang, Zaiwen Wen, Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Weiran Shi, Xinyi Guo, Xuran Sun, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Splittings of finite index types

A family on `Fin (2 * m)` can be split into two contiguous halves or
into its even and odd subsequences. A sum over this type can be reindexed
as a sum of adjacent even–odd pairs. The file also splits a piecewise
sum at a threshold, combines permutations on consecutive blocks, and
embeds finite subsets by shifting their indices and adjoining zero.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 2.7.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

open scoped BigOperators

/-- There is a permutation sending the indices in `K` precisely to the ranks below `K.card`. -/
lemma exists_block_order_permutation {n : ℕ} (K : Finset (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i ∈ K ↔ (σ i : Nat) < K.card := by
  classical
  let splitIndex : Fin n ≃ ↥K ⊕ {i // i ∉ K} :=
    (Equiv.sumCompl fun i : Fin n ↦ i ∈ K).symm
  let blockIndex : ↥K ≃ Fin K.card := Finset.equivFin K
  let complSubtype :
      {i : Fin n // i ∉ K} ≃ ↥(Kᶜ) :=
    { toFun := fun i ↦
        match i with
        | ⟨j, hj⟩ => ⟨j, by simpa [Finset.mem_compl] using hj⟩
      invFun := fun i ↦
        match i with
        | ⟨j, hj⟩ => ⟨j, by simpa [Finset.mem_compl] using hj⟩
      left_inv := by
        intro i
        cases i
        rfl
      right_inv := by
        intro i
        cases i
        rfl }
  let complIndexKc : ↥(Kᶜ) ≃ Fin (n - K.card) :=
    Finset.equivFinOfCardEq (by simp [Finset.card_compl, Fintype.card_fin])
  let complIndex : {i // i ∉ K} ≃ Fin (n - K.card) :=
    complSubtype.trans complIndexKc
  have hcard_sum : K.card + (n - K.card) = n := by
    simpa [Fintype.card_fin] using Nat.add_sub_of_le (Finset.card_le_univ K)
  let σ : Equiv.Perm (Fin n) :=
    ((splitIndex.trans (Equiv.sumCongr blockIndex complIndex)).trans finSumFinEquiv).trans
      (Fin.castOrderIso hcard_sum).toEquiv
  refine ⟨σ, ?_⟩
  intro i
  constructor
  · intro hi
    -- The `K`-part of the split lands in the initial `K.card` segment after concatenation.
    simp [σ, splitIndex, blockIndex, complSubtype, complIndexKc, complIndex, hi]
  · intro hiσ
    by_contra hiK
    -- Outside `K`, the concatenated index is in the trailing block, so it cannot be `< K.card`.
    have hσi :
        (σ i : Nat) = K.card + ((complIndex ⟨i, hiK⟩ : Fin (n - K.card)) : Nat) := by
      simp [σ, splitIndex, blockIndex, complSubtype, complIndexKc, complIndex, hiK]
    omega

namespace Fin

universe u

/-- The first contiguous half of a family indexed by `Fin (2 * m)`. -/
@[expose] def firstHalf {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (finProdFinEquiv ((0 : Fin 2), i))

/-- The first half evaluates the family at the coordinate with block index zero. -/
theorem firstHalf_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    firstHalf m f i = f (finProdFinEquiv ((0 : Fin 2), i)) :=
  rfl

/-- The second contiguous half of a family indexed by `Fin (2 * m)`. -/
@[expose] def secondHalf {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (finProdFinEquiv ((1 : Fin 2), i))

/-- The second half evaluates the family at the coordinate with block index one. -/
theorem secondHalf_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    secondHalf m f i = f (finProdFinEquiv ((1 : Fin 2), i)) :=
  rfl

/-- The even coordinate map `i ↦ 2 * i` from `Fin m` into `Fin (2 * m)`. -/
@[expose] def evenIndex (m : ℕ) : Fin m → Fin (2 * m) :=
  fun i ↦ (finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (0 : Fin 2)))

/-- The odd coordinate map `i ↦ 2 * i + 1` from `Fin m` into `Fin (2 * m)`. -/
@[expose] def oddIndex (m : ℕ) : Fin m → Fin (2 * m) :=
  fun i ↦ (finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (1 : Fin 2)))

/-- The even-indexed subsequence `f₀, f₂, …, f_(2m-2)` of a family on `Fin (2 * m)`. -/
@[expose] def evenPart {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (evenIndex m i)

/-- The even subsequence evaluates the family at the product coordinate of parity zero. -/
theorem evenPart_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    evenPart m f i =
      f ((finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (0 : Fin 2)))) :=
  rfl

/-- The odd-indexed subsequence `f₁, f₃, …, f_(2m-1)` of a family on `Fin (2 * m)`. -/
@[expose] def oddPart {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) : Fin m → α :=
  fun i ↦ f (oddIndex m i)

/-- The odd subsequence evaluates the family at the product coordinate of parity one. -/
theorem oddPart_apply {α : Type u} (m : ℕ) (f : Fin (2 * m) → α) (i : Fin m) :
    oddPart m f i =
      f ((finCongr (Nat.mul_comm m 2)) (finProdFinEquiv (i, (1 : Fin 2)))) :=
  rfl

/-- The coordinate in the first contiguous half has the unshifted value `i`. -/
theorem firstHalfIndex_val (m : ℕ) (i : Fin m) :
    ((finProdFinEquiv ((0 : Fin 2), i)) : ℕ) = i := by
  simp [finProdFinEquiv]

/-- The coordinate in the second contiguous half has value `m + i`. -/
theorem secondHalfIndex_val (m : ℕ) (i : Fin m) :
    ((finProdFinEquiv ((1 : Fin 2), i)) : ℕ) = m + i := by
  simp [finProdFinEquiv, Nat.add_comm]

/-- The even coordinate selected by `i` has value `2 * i`. -/
theorem evenIndex_val (m : ℕ) (i : Fin m) :
    (evenIndex m i : ℕ) = 2 * i := by
  simp [evenIndex, finProdFinEquiv]

/-- The odd coordinate selected by `i` has value `2 * i + 1`. -/
theorem oddIndex_val (m : ℕ) (i : Fin m) :
    (oddIndex m i : ℕ) = 2 * i + 1 := by
  simp [oddIndex, finProdFinEquiv, Nat.add_comm]

/-- A sum over `Fin (2 * m)` in an additive commutative monoid can be reindexed by
pairing the even and odd coordinates at each index of `Fin m`. -/
theorem sum_univ_two_mul {α : Type u} [AddCommMonoid α] (m : ℕ) (g : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), g j = ∑ i : Fin m, (g (evenIndex m i) + g (oddIndex m i)) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    (finProdFinEquiv : Fin m × Fin 2 ≃ Fin (m * 2)).trans (finCongr (Nat.mul_comm m 2))
  calc
    ∑ j : Fin (2 * m), g j = ∑ x : Fin m × Fin 2, g (e x) := by
      symm
      exact Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun x ↦ rfl)
    _ = ∑ i : Fin m, ∑ b : Fin 2, g (e (i, b)) :=
      Fintype.sum_prod_type (fun x ↦ g (e x))
    _ = ∑ i : Fin m, (g (evenIndex m i) + g (oddIndex m i)) := by
      simp [Fin.sum_univ_two, e, evenIndex, oddIndex]

/-- Extending permutations on two consecutive `Fin` blocks gives a
permutation of the concatenated block. -/
@[expose] def splitBlockPerm {m n : ℕ}
    (ρ₁ : Equiv.Perm (Fin m))
    (ρ₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr ρ₁ ρ₂)).trans finSumFinEquiv

/-- `splitBlockPerm` acts by `ρ₁` on the left block. -/
theorem splitBlockPerm_apply_castAdd
    {m n : ℕ}
    (ρ₁ : Equiv.Perm (Fin m))
    (ρ₂ : Equiv.Perm (Fin n))
    (i : Fin m) :
    splitBlockPerm ρ₁ ρ₂ (Fin.castAdd n i) = Fin.castAdd n (ρ₁ i) := by
  -- The sum equivalence preserves the left summand.
  simp [splitBlockPerm]

/-- `splitBlockPerm` acts by `ρ₂` on the right block. -/
theorem splitBlockPerm_apply_natAdd
    {m n : ℕ}
    (ρ₁ : Equiv.Perm (Fin m))
    (ρ₂ : Equiv.Perm (Fin n))
    (i : Fin n) :
    splitBlockPerm ρ₁ ρ₂ (Fin.natAdd m i) = Fin.natAdd m (ρ₂ i) := by
  -- The sum equivalence preserves the right summand.
  simp [splitBlockPerm]

/-- Embed subsets of `Fin n` into subsets of `Fin (n + 1)` by shifting every element to its
successor and adjoining the root `0`. -/
@[expose] def rootedSubsetEmbedding (n : ℕ) :
    Finset (Fin (n)) ↪ Finset (Fin (n + 1)) where
  toFun := fun U ↦ insert 0 (U.map (Fin.succEmb n))
  inj' := by
    intro U V hUV
    have hzeroU : (0 : Fin (n + 1)) ∉ U.map (Fin.succEmb n) := by
      intro h
      rcases Finset.mem_map.mp h with ⟨u, -, hu⟩
      exact Fin.succ_ne_zero u hu
    have hzeroV : (0 : Fin (n + 1)) ∉ V.map (Fin.succEmb n) := by
      intro h
      rcases Finset.mem_map.mp h with ⟨v, -, hv⟩
      exact Fin.succ_ne_zero v hv
    have hErase :
        (insert 0 (U.map (Fin.succEmb n))).erase 0 =
          (insert 0 (V.map (Fin.succEmb n))).erase 0 := by
      exact congrArg (fun W : Finset (Fin (n + 1)) ↦ W.erase 0) hUV
    rw [Finset.erase_insert hzeroU, Finset.erase_insert hzeroV] at hErase
    exact (Finset.map_injective (Fin.succEmb n)) hErase

/-- The rooted embedding always inserts the root and raises the cardinality
by exactly one. -/
lemma rootedSubsetEmbedding_card
    (n : ℕ) (U : Finset (Fin (n))) :
    (rootedSubsetEmbedding n U).card = U.card + 1 := by
  -- The shifted image misses `0`, so inserting the root contributes exactly one new element.
  have hzero :
      (0 : Fin (n + 1)) ∉ U.map (Fin.succEmb n) := by
    intro h
    rcases Finset.mem_map.mp h with ⟨u, -, hu⟩
    exact Fin.succ_ne_zero u hu
  calc
    (rootedSubsetEmbedding n U).card
        = (insert 0 (U.map (Fin.succEmb n))).card := by
            rfl
    _ = (U.map (Fin.succEmb n)).card + 1 := by simp [hzero]
    _ = U.card + 1 := by simp

/-- Away from the root `0`, membership in the rooted embedding is exactly
source membership after applying `Fin.succ`. -/
lemma succ_mem_rootedSubsetEmbedding_iff
    (n : ℕ) (U : Finset (Fin (n))) (u : Fin (n)) :
    u.succ ∈ rootedSubsetEmbedding n U ↔ u ∈ U := by
  constructor
  · intro hu
    rw [rootedSubsetEmbedding] at hu
    rcases Finset.mem_insert.mp hu with hzero | hmap
    · exact False.elim (Fin.succ_ne_zero u hzero)
    · rcases Finset.mem_map.mp hmap with ⟨v, hv, hvu⟩
      have hvu' : v = u := by
        simpa using hvu
      exact hvu' ▸ hv
  · intro hu
    rw [rootedSubsetEmbedding]
    exact Finset.mem_insert.mpr <|
      Or.inr (Finset.mem_map.mpr ⟨u, hu, rfl⟩)

/-- The sum of values defined piecewise at a threshold is the sum over the two
subtypes of indices below and at or above the threshold. -/
lemma sum_piecewise_lt_ge
    {m k : ℕ} {α : Type*} [AddCommMonoid α]
    (headVal : {i : Fin m // i.1 < k} → α)
    (tailVal : {i : Fin m // k ≤ i.1} → α) :
    (∑ i : Fin m,
        if hi : i.1 < k then headVal ⟨i, hi⟩ else tailVal ⟨i, Nat.le_of_not_gt hi⟩) =
      (∑ i : {i : Fin m // i.1 < k}, headVal i) +
      (∑ i : {i : Fin m // k ≤ i.1}, tailVal i) := by
  classical
  let splitVal : Fin m → α := fun i =>
    if hi : i.1 < k then headVal ⟨i, hi⟩ else tailVal ⟨i, Nat.le_of_not_gt hi⟩
  have hsplit :
      (∑ i : Fin m, splitVal i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), splitVal i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), splitVal i) := by
    simpa [splitVal] using
      (Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m => i.1 < k) (f := splitVal)).symm
  have hheadFilter :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), splitVal i) =
        ∑ i : {i : Fin m // i.1 < k}, headVal i := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), splitVal i) =
          ∑ i : {i : Fin m // i.1 < k}, splitVal i.1 := by
            symm
            simpa using
              (Finset.sum_subtype_eq_sum_filter
                (s := (Finset.univ : Finset (Fin m)))
                (p := fun i : Fin m => i.1 < k) (f := splitVal))
      _ = ∑ i : {i : Fin m // i.1 < k}, headVal i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [splitVal, i.2]
  have hfilterTailEq :
      Finset.univ.filter (fun i : Fin m => ¬ i.1 < k) =
        Finset.univ.filter (fun i : Fin m => k ≤ i.1) := by
    ext i
    simp
  have htailFilter :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), splitVal i) =
        ∑ i : {i : Fin m // k ≤ i.1}, tailVal i := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), splitVal i) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => k ≤ i.1), splitVal i) := by
            rw [hfilterTailEq]
      _ = ∑ i : {i : Fin m // k ≤ i.1}, splitVal i.1 := by
            symm
            simpa using
              (Finset.sum_subtype_eq_sum_filter
                (s := (Finset.univ : Finset (Fin m)))
                (p := fun i : Fin m => k ≤ i.1) (f := splitVal))
      _ = ∑ i : {i : Fin m // k ≤ i.1}, tailVal i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hnot : ¬ i.1.1 < k := Nat.not_lt_of_ge i.2
            simp [splitVal, hnot]
  calc
    (∑ i : Fin m,
        if hi : i.1 < k then headVal ⟨i, hi⟩ else tailVal ⟨i, Nat.le_of_not_gt hi⟩) =
        ∑ i : Fin m, splitVal i := by
          simp [splitVal]
    _ =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k), splitVal i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), splitVal i) :=
      hsplit
    _ = (∑ i : {i : Fin m // i.1 < k}, headVal i) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 < k), splitVal i) := by
      rw [hheadFilter]
    _ = (∑ i : {i : Fin m // i.1 < k}, headVal i) +
          (∑ i : {i : Fin m // k ≤ i.1}, tailVal i) := by
      rw [htailFilter]

end Fin
