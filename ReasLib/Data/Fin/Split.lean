/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Ziyu Wang, Zaiwen Wen, Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Weiran Shi, Xinyi Guo, Xuran Sun, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, xdedlhqhw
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

end Fin
