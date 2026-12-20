/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Monotone.MonovaryOrder

/-!
# Decreasing rearrangements of finite real tuples

`descendingRearrangement` sorts the coordinates into weakly decreasing order.
It is invariant under coordinate permutations and idempotent. The
Hardy–Littlewood–Pólya inequality bounds the dot product of two tuples by
the dot product of their decreasing rearrangements. Equality holds exactly
when one permutation sorts both tuples into decreasing order.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

@[expose] public section

variable {n : ℕ}

/-- The decreasing rearrangement of a vector `x` is obtained by sorting its coordinates in
weakly decreasing order. -/
noncomputable def descendingRearrangement (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort x ∘ Fin.revPerm

/-- The coordinate of a decreasing rearrangement is obtained by sorting and then reversing the
coordinate index. -/
theorem descendingRearrangement_apply (x : Fin n → ℝ) (i : Fin n) :
    descendingRearrangement x i = x (Tuple.sort x (Fin.revPerm i)) := by
  rfl

/-- Decreasing rearrangement is unchanged by permuting coordinates before sorting. -/
lemma descendingRearrangement_comp_perm
    (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    descendingRearrangement (x ∘ σ) = descendingRearrangement x := by
  -- Sorting after a permutation gives the same sorted tuple, so the canonical representative is
  -- unchanged on the whole permutation orbit.
  funext i
  simpa [descendingRearrangement, Function.comp_assoc] using
    congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := x) (σ := σ)) (Fin.revPerm i)

/-- The decreasing rearrangement of a real finite vector is antitone. -/
theorem descendingRearrangement_antitone (x : Fin n → ℝ) : Antitone (descendingRearrangement x) := by
  -- The tuple `x ∘ Tuple.sort x` is monotone, and composing with `Fin.revPerm` reverses the order.
  simpa [Function.comp_def, descendingRearrangement] using
    (Tuple.monotone_sort x).comp_antitone Fin.rev_anti

/-- Decreasing rearrangement is idempotent. -/
theorem descendingRearrangement_idempotent (x : Fin n → ℝ) :
    descendingRearrangement (descendingRearrangement x) = descendingRearrangement x := by
  -- The first rearrangement already differs from `x` only by a permutation, so sorting again does
  -- nothing.
  simpa [descendingRearrangement, Function.comp_assoc, Equiv.Perm.coe_mul] using!
    (descendingRearrangement_comp_perm x (Tuple.sort x * Fin.revPerm))

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- If a permutation preserves equality in the rearrangement step, then
every strict spectral cut of `y` is sent to an upward-closed set for the `x`-order. -/
lemma positive_weight_perm_preserves_strict_y_cuts
    {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) {i j : Fin n}
    (hi : σ i ≤ m) (hj : ⟨m.1 + 1, hm⟩ ≤ σ j) :
    x i ≥ x j := by
  -- A strict `y`-gap forces the top-cut images to carry larger `y`-values than the bottom ones.
  have hyi_ge : y (σ i) ≥ y m := hy hi
  have hyj_le : y (σ j) ≤ y ⟨m.1 + 1, hm⟩ := hy hj
  have hyij_lt : y (σ j) < y (σ i) := by
    exact lt_of_le_of_lt hyj_le (lt_of_lt_of_le hgap hyi_ge)
  -- Monovariance then transfers that strict `y`-ordering back to the corresponding `x`-ordering.
  exact hmono (i := j) (j := i) hyij_lt

/-- For a strict `y`-cut, the corresponding prefix-indicator along a
permutation is itself monovary with `x`. -/
lemma strict_y_cut_indicator_monovary
    {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    Monovary x (fun i => if σ i ≤ m then (1 : ℝ) else 0) := by
  intro i j hij
  -- A strict increase of the indicator means that `j` lands in the prefix cut while `i` does not.
  have htop : σ j ≤ m := by
    by_contra hj
    by_cases hi : σ i ≤ m
    · simp [hi, hj] at hij
      norm_num at hij
    · simp [hi, hj] at hij
  have hbottom : ¬ σ i ≤ m := by
    by_contra hi
    simp [hi, htop] at hij
  have hsucc : ⟨m.1 + 1, hm⟩ ≤ σ i := by
    exact Nat.succ_le_of_lt (lt_of_not_ge hbottom)
  -- Apply the cut-order lemma with the top-cut row first and the bottom-cut row second.
  exact positive_weight_perm_preserves_strict_y_cuts hy hmono m hm hgap htop hsucc

/-- If a permutation preserves equality at a strict `y`-cut, then the
corresponding `0/1` prefix indicator has the same pairing with `x` as the unpermuted indicator. -/
lemma strict_y_cut_indicator_dotProduct_eq
    {x y : Fin n → ℝ} (hy : Antitone y) (hxy : Monovary x y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) :
    ∑ i, x i * (if σ i ≤ m then (1 : ℝ) else 0) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  -- First show that the unpermuted prefix indicator is itself a rearrangement equality case.
  have hxe : Monovary x e := by
    simpa [e, Function.comp_apply] using!
      (strict_y_cut_indicator_monovary (σ := Equiv.refl (Fin n)) hy hxy m hm hgap)
  -- Then transport the same strict-cut argument through the permutation `σ`.
  have hxeσ : Monovary x (e ∘ σ) := by
    simpa [e, Function.comp_apply] using!
      (strict_y_cut_indicator_monovary (σ := σ) hy hmono m hm hgap)
  -- Equality in the rearrangement inequality for the binary indicator gives the desired sum.
  have hEq :
      ∑ i, x i * e (σ i) = ∑ i, x i * e i := by
    exact (hxe.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)).2 hxeσ
  simpa [e, dotProduct] using hEq

/-- A permutation sends exactly `m + 1` indices into the first
`m + 1` positions. -/
lemma perm_prefix_preimage_card (π : Equiv.Perm (Fin n)) (m : Fin n) :
    (Finset.univ.filter fun i : Fin n => π i ≤ m).card = m.1 + 1 := by
  classical
  have hs :
      (Finset.univ.filter fun i : Fin n => π i ≤ m) =
        (Finset.univ.filter fun j : Fin n => j ≤ m).map π.symm.toEmbedding := by
    ext i
    simp
  rw [hs, Finset.card_map, Finset.filter_ge_eq_Iic, Fin.card_Iic]

/-- A strict gap in an antitone sequence separates all indices across the
corresponding cut. -/
lemma antitone_strict_cut_separates
    {x : Fin n → ℝ} (hx : Antitone x)
    (r : Fin n) (hr : (r : ℕ) + 1 < n)
    (hgap : x r > x ⟨r.1 + 1, hr⟩) {i j : Fin n}
    (hi : i ≤ r) (hj : r < j) :
    x i > x j := by
  -- Compare `i` and `j` to the two sides of the strict gap at `r`.
  have hxi : x i ≥ x r := by
    simpa using hx hi
  have hsucc_le : (⟨r.1 + 1, hr⟩ : Fin n) ≤ j := by
    exact Nat.succ_le_of_lt hj
  have hxj : x ⟨r.1 + 1, hr⟩ ≥ x j := hx hsucc_le
  calc
    x i ≥ x r := hxi
    _ > x ⟨r.1 + 1, hr⟩ := hgap
    _ ≥ x j := hxj

/-- A permutation making two antitone sequences monovary respects the one-sided support
restrictions at strict cuts of both sequences. -/
lemma ordered_positive_weight_perm_cut_support
    {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    {π : Equiv.Perm (Fin n)} (hmono : Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i : Fin n⦄, r < i → ¬ π i ≤ m) ∧
      (r < m → ∀ ⦃i : Fin n⦄, i ≤ r → ¬ m < π i)) := by
  constructor
  · intro hmr i hi hiprefix
    by_cases hcross : ∃ j : Fin n, j ≤ r ∧ m < π j
    · rcases hcross with ⟨j, hj, hjπ⟩
      -- A crossing from below to the `y`-prefix forces the opposite-side row to have larger
      -- `x`, contradicting the strict `x`-gap at `r`.
      have hmono_cut :
          x i ≥ x j := by
        have hsucc : (⟨m.1 + 1, hm⟩ : Fin n) ≤ π j := Nat.succ_le_of_lt hjπ
        exact positive_weight_perm_preserves_strict_y_cuts hy hmono m hm hgap_y hiprefix hsucc
      have hsep : x j > x i := antitone_strict_cut_separates hx r hr hgap_x hj hi
      exact not_le_of_gt hsep hmono_cut
    · -- If no top row exits the `y`-prefix, then the lower crossing row makes the prefix preimage
      -- strictly larger than allowed by cardinality.
      have hsub :
          Finset.univ.filter (fun j : Fin n => j ≤ r) ⊆
            Finset.univ.filter (fun j : Fin n => π j ≤ m) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hjπ
        exact hcross ⟨j, hj, lt_of_not_ge hjπ⟩
      have hstrict :
          Finset.univ.filter (fun j : Fin n => j ≤ r) ⊂
            Finset.univ.filter (fun j : Fin n => π j ≤ m) := by
        refine ⟨hsub, ?_⟩
        intro hts
        have hi_mem :
            i ∈ Finset.univ.filter (fun j : Fin n => π j ≤ m) := by
          simp [hiprefix]
        have : i ∈ Finset.univ.filter (fun j : Fin n => j ≤ r) := hts hi_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact (not_le_of_gt hi) this
      have hcard_lt := Finset.card_lt_card hstrict
      rw [Finset.filter_ge_eq_Iic, Fin.card_Iic, perm_prefix_preimage_card] at hcard_lt
      omega
  · intro hrm i hi hsuffix
    have hcross : ∃ j : Fin n, r < j ∧ π j ≤ m := by
      by_contra hcross
      -- Otherwise every preimage of the `y`-prefix would lie above the strict `x`-cut, but there
      -- are too many such preimages when `r < m`.
      have hsub :
          Finset.univ.filter (fun j : Fin n => π j ≤ m) ⊆
            Finset.univ.filter (fun j : Fin n => j ≤ r) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have : ¬ r < j := by
          intro hrj
          exact hcross ⟨j, hrj, hj⟩
        exact le_of_not_gt this
      have hcard_le := Finset.card_le_card hsub
      rw [perm_prefix_preimage_card, Finset.filter_ge_eq_Iic, Fin.card_Iic] at hcard_le
      omega
    rcases hcross with ⟨j, hj, hjπ⟩
    -- A crossing from the `x`-prefix to the `y`-suffix is incompatible with the forced lower row
    -- landing back in the `y`-prefix.
    have hmono_cut :
        x j ≥ x i := by
      have hsucc : (⟨m.1 + 1, hm⟩ : Fin n) ≤ π i := Nat.succ_le_of_lt hsuffix
      exact positive_weight_perm_preserves_strict_y_cuts hy hmono m hm hgap_y hjπ hsucc
    have hsep : x i > x j := antitone_strict_cut_separates hx r hr hgap_x hi hj
    exact not_le_of_gt hsep hmono_cut

/-- If an antitone ordered list takes different values at `i < j`, then
some adjacent pair strictly drops between `i` and `j`. -/
lemma antitone_distinct_values_have_strict_cut_between
    {x : Fin n → ℝ} (hx : Antitone x) {i j : Fin n} (hij : i < j) (hneq : x i ≠ x j) :
    ∃ r : Fin n, ∃ hr : (r : ℕ) + 1 < n, i ≤ r ∧ r < j ∧ x r > x ⟨r.1 + 1, hr⟩ := by
  -- The antitone ordering turns the endpoint inequality into a strict drop from `i` down to `j`.
  have hij_lt : x i > x j := by
    have hij_le : x j ≤ x i := by simpa using hx (show i ≤ j from le_of_lt hij)
    exact lt_of_le_of_ne hij_le (Ne.symm hneq)
  let P : ℕ → Prop := fun k ↦ ∃ hk : k < j.1, x ⟨k, lt_trans hk j.2⟩ > x j
  have hPi : P i.1 := by
    refine ⟨hij, ?_⟩
    simpa using hij_lt
  let rNat := Nat.findGreatest P j.1
  have hPr : P rNat := Nat.findGreatest_spec (show i.1 ≤ j.1 from Nat.le_of_lt hij) hPi
  have hirNat : i.1 ≤ rNat := Nat.le_findGreatest (show i.1 ≤ j.1 from Nat.le_of_lt hij) hPi
  rcases hPr with ⟨hrNat_lt_j, hPr_val⟩
  have hrNat_lt_n : rNat < n := lt_trans hrNat_lt_j j.2
  have hrNat_succ_lt_n : rNat + 1 < n := by
    omega
  have hnext_le : x ⟨rNat + 1, hrNat_succ_lt_n⟩ ≤ x j := by
    by_cases hnext_eq : rNat + 1 = j.1
    · simpa [hnext_eq]
    · have hnext_lt_j : rNat + 1 < j.1 := by omega
      have hnotP : ¬ P (rNat + 1) :=
        Nat.findGreatest_is_greatest (show rNat < rNat + 1 by omega) (show rNat + 1 ≤ j.1 by omega)
      have hnot_gt : ¬ x ⟨rNat + 1, lt_trans hnext_lt_j j.2⟩ > x j := by
        intro hgt
        exact hnotP ⟨hnext_lt_j, hgt⟩
      exact by
        simpa using le_of_not_gt hnot_gt
  let r : Fin n := ⟨rNat, hrNat_lt_n⟩
  refine ⟨r, hrNat_succ_lt_n, ?_, ?_, ?_⟩
  · simpa [r] using! hirNat
  · simpa [r] using! hrNat_lt_j
  · have hPr_val' : x r > x j := by
        simpa [r] using hPr_val
    simpa [r] using lt_of_le_of_lt hnext_le hPr_val'

/-- Two antitone finite tuples with the same multiset of entries agree
pointwise. -/
lemma antitone_eq_of_multiset_eq
    {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hf : Antitone f) (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have hperm : List.Perm (List.ofFn f) (List.ofFn g) := by
    have hLists : ((List.ofFn f : List α) : Multiset α) = (List.ofFn g : List α) := by
      simpa [Fin.univ_val_map] using hfg
    exact Multiset.coe_eq_coe.mp hLists
  -- Antitone tuples are the unique decreasing representatives of their common multiset.
  exact List.ofFn_injective <|
    hperm.eq_of_pairwise' hf.sortedGE_ofFn.pairwise hg.sortedGE_ofFn.pairwise

/-- Sorting a tuple in decreasing order recovers the unique antitone
representative of its multiset. -/
lemma sort_toDual_eq_of_antitone_multiset_eq
    {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f ∘ Tuple.sort (OrderDual.toDual ∘ f) = g := by
  have hsorted : Antitone (f ∘ Tuple.sort (OrderDual.toDual ∘ f)) := by
    -- Sorting `toDual ∘ f` in increasing order is the same as sorting `f` in decreasing order.
    simpa [Function.comp_assoc] using
      (Tuple.monotone_sort (OrderDual.toDual ∘ f) : Monotone
        (((OrderDual.toDual ∘ f) ∘ Tuple.sort (OrderDual.toDual ∘ f))))
  have hperm :
      List.Perm (List.ofFn (f ∘ Tuple.sort (OrderDual.toDual ∘ f))) (List.ofFn f) := by
    exact (Tuple.sort (OrderDual.toDual ∘ f)).ofFn_comp_perm f
  have hsortedMultiset :
      Multiset.map (f ∘ Tuple.sort (OrderDual.toDual ∘ f)) Finset.univ.val =
        Multiset.map f Finset.univ.val := by
    have hLists :
        ((List.ofFn (f ∘ Tuple.sort (OrderDual.toDual ∘ f)) : List α) : Multiset α) =
          (List.ofFn f : List α) := by
      exact Multiset.coe_eq_coe.mpr hperm
    simpa [Fin.univ_val_map] using! hLists
  -- The decreasingly sorted tuple and the target antitone tuple are two antitone representatives
  -- of the same multiset, hence they agree pointwise.
  exact antitone_eq_of_multiset_eq hsorted hg (hsortedMultiset.trans hfg)

/-- Composing a finite tuple with a permutation preserves the multiset of
its entries. -/
lemma multiset_map_comp_perm
    {α : Type*} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    Multiset.map (f ∘ σ) Finset.univ.val = Multiset.map f Finset.univ.val := by
  have hperm : List.Perm (List.ofFn (f ∘ σ)) (List.ofFn f) := σ.ofFn_comp_perm f
  have hLists :
      ((List.ofFn (f ∘ σ) : List α) : Multiset α) = (List.ofFn f : List α) := by
    exact Multiset.coe_eq_coe.mpr hperm
  -- Reading the tuple as a multiset forgets only the order, so permutation leaves it unchanged.
  simpa [Fin.univ_val_map] using! hLists

/-- The `0/1` indicator of a prefix in `Fin n` is antitone in the
ambient order. -/
lemma prefix_indicator_antitone (m : Fin n) :
    Antitone (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
  intro i j hij
  by_cases hj : j ≤ m
  · have hi : i ≤ m := le_trans hij hj
    simp [hi, hj]
  · by_cases hi : i ≤ m
    · simp [hi, hj]
    · simp [hi, hj]

/-- If a prefix of `z` already attains the same pairing with the binary
prefix indicator as the decreasing rearrangement `x`, then no larger entry of `z` can sit past
that cut. -/
lemma prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion
    (x z : Fin n → ℝ)
    (hx : Antitone x)
    (hzx : Multiset.map z Finset.univ.val = Multiset.map x Finset.univ.val)
    (m : Fin n)
    (hPrefixEq :
      dotProduct z (fun i => if i ≤ m then (1 : ℝ) else 0) =
        dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0)) :
    ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ z)
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  have hxz_sorted : z ∘ τ = x := sort_toDual_eq_of_antitone_multiset_eq hx hzx
  have hxz_eval : ∀ k : Fin n, x k = z (τ k) := by
    intro k
    simpa [Function.comp_apply] using (congrFun hxz_sorted k).symm
  have hxe : Monovary x e := hx.monovary (prefix_indicator_antitone m)
  have hEqτ : ∑ k, x k * e (τ k) = dotProduct x e := by
    -- Rewrite the sorted tuple back to `z`, then reindex the sum along the sorting permutation.
    calc
      ∑ k, x k * e (τ k) = ∑ k, z (τ k) * e (τ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hxz_eval]
      _ = ∑ k, z k * e k := by
        simpa using (Equiv.sum_comp τ (fun k : Fin n => z k * e k))
      _ = dotProduct z e := by
        simp [dotProduct]
      _ = dotProduct x e := hPrefixEq
  have hxeτ : Monovary x (e ∘ τ) :=
    (hxe.sum_mul_comp_perm_eq_sum_mul_iff (σ := τ)).1 hEqτ
  intro i j hi hj
  -- Equality in the prefix bound forces the original cut to already be decreasing across it.
  have hlt : (e ∘ τ) (τ.symm j) < (e ∘ τ) (τ.symm i) := by
    simp [e, Function.comp_apply, hi, not_le_of_gt hj]
  have hle : x (τ.symm j) ≤ x (τ.symm i) := hxeτ hlt
  have hleft : x (τ.symm j) = z j := by
    simpa [Function.comp_apply] using (congrFun hxz_sorted (τ.symm j)).symm
  have hright : x (τ.symm i) = z i := by
    simpa [Function.comp_apply] using (congrFun hxz_sorted (τ.symm i)).symm
  linarith

/-- Blockwise monotonicity inside equal `y`-fibers, together with
strict-cut monotonicity across every strict `y`-gap, upgrades to global antitonicity. -/
lemma blockwise_and_strict_cut_antitone_implies_antitone
    (y z : Fin n → ℝ)
    (hy : Antitone y)
    (hBlock : ∀ ⦃i j : Fin n⦄, i ≤ j → y i = y j → z i ≥ z j)
    (hCut :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        y m > y ⟨m.1 + 1, hm⟩ →
          ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j) :
    Antitone z := by
  intro i j hij
  by_cases hEq : y i = y j
  · exact hBlock hij hEq
  · by_cases hijEq : i = j
    · subst hijEq
      exact le_rfl
    · have hij_lt : i < j := lt_of_le_of_ne hij hijEq
      -- A strict drop of `y` between `i` and `j` is witnessed by one adjacent strict cut.
      obtain ⟨m, hm, him, hmj, hgap⟩ :=
        antitone_distinct_values_have_strict_cut_between hy hij_lt hEq
      exact hCut m hm hgap him hmj

/-- A tuple with the same multiset as an antitone tuple equals it if it is antitone inside the
fibers of a second antitone tuple and has matching sums at every strict cut of that tuple. -/
lemma ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces
    (xOrd yOrd zOrd : Fin n → ℝ)
    (hxOrd_antitone : Antitone xOrd)
    (hyOrd_antitone : Antitone yOrd)
    (hZOrdMultiset : Multiset.map zOrd Finset.univ.val = Multiset.map xOrd Finset.univ.val)
    (hBlockAntitone : ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j)
    (hPrefixEq :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0)) :
    zOrd = xOrd := by
  have hCut :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → zOrd i ≥ zOrd j := by
    intro m hm hgap
    -- Each strict `yOrd` cut is rigid because the prefix sum of `zOrd` already matches the
    -- decreasing rearrangement `xOrd` at that cut.
    exact prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion
      xOrd zOrd hxOrd_antitone hZOrdMultiset m (hPrefixEq m hm hgap)
  have hzOrd_antitone : Antitone zOrd :=
    blockwise_and_strict_cut_antitone_implies_antitone
      yOrd zOrd hyOrd_antitone hBlockAntitone hCut
  -- Once `zOrd` is antitone, it is the same decreasing representative of the common multiset.
  exact antitone_eq_of_multiset_eq hzOrd_antitone hxOrd_antitone hZOrdMultiset

/-- The decreasing rearrangement is obtained by sorting the tuple in the dual order. -/
theorem descendingRearrangement_eq_comp_sort_toDual (x : Fin n → ℝ) :
    descendingRearrangement x = x ∘ Tuple.sort (OrderDual.toDual ∘ x) := by
  symm
  apply sort_toDual_eq_of_antitone_multiset_eq (descendingRearrangement_antitone x)
  simpa [descendingRearrangement, Function.comp_assoc, Equiv.Perm.coe_mul] using!
    (multiset_map_comp_perm x (Tuple.sort x * Fin.revPerm)).symm

/-- An antitone permutation of `x` is an antitone tuple obtained by reindexing `x`. -/
private def IsAntitonePerm {N : ℕ} (x xDown : Fin N → ℝ) : Prop :=
  Antitone xDown ∧ ∃ σ : Equiv.Perm (Fin N), xDown = x ∘ σ

/-- The canonical decreasing rearrangement is an antitone permutation of the original tuple. -/
private theorem isAntitonePerm_descendingRearrangement
    {N : ℕ} (x : Fin N → ℝ) :
    IsAntitonePerm x (descendingRearrangement x) := by
  exact ⟨descendingRearrangement_antitone x, Tuple.sort (OrderDual.toDual ∘ x),
    descendingRearrangement_eq_comp_sort_toDual x⟩

/-- The original dot product equals the dot product of the permuted tuples after reindexing the
second tuple by the relative permutation. -/
private lemma dotProduct_eq_sorted_dotProduct_comp_perm
    {N : ℕ} {x y xDown yDown : Fin N → ℝ}
    {σx σy : Equiv.Perm (Fin N)}
    (hxEq : xDown = x ∘ σx) (hyEq : yDown = y ∘ σy) :
    dotProduct x y = dotProduct xDown (yDown ∘ (σx.trans σy.symm)) := by
  have hyComp : y ∘ σx = yDown ∘ (σx.trans σy.symm) := by
    funext i
    simp [hyEq]
  -- Move both vectors through the sorting permutation of `x`, then identify the induced
  -- permutation on the sorted version of `y`.
  calc
    dotProduct x y = dotProduct (x ∘ σx) (y ∘ σx) :=
      (Equiv.sum_comp σx (fun i : Fin N => x i * y i)).symm
    _ = dotProduct xDown (y ∘ σx) := by
      simp [hxEq]
    _ = dotProduct xDown (yDown ∘ (σx.trans σy.symm)) := by
      simp [hyComp]

/-- If a permuted antitone tuple `yDown` monovaries with the antitone tuple `xDown`, reindexing
within equal-value blocks of `xDown` recovers `yDown`. -/
private theorem exists_block_preserving_perm_of_monovary_sorted_comp
    {N : ℕ} {xDown yDown : Fin N → ℝ}
    (hxAnti : Antitone xDown) (hyAnti : Antitone yDown)
    (τ : Equiv.Perm (Fin N))
    (hmono : Monovary xDown (yDown ∘ τ)) :
    ∃ ρ : Equiv.Perm (Fin N), xDown ∘ ρ = xDown ∧ yDown ∘ τ ∘ ρ = yDown := by
  classical
  obtain ⟨auxOrder, hxAux, hyAux⟩ := hmono.exists_antitone
  let e : @OrderIso (Fin N) (Fin N) instLEFin auxOrder.toLE :=
    @monoEquivOfFin (Fin N) _ auxOrder N (Fintype.card_fin N)
  let ρ : Equiv.Perm (Fin N) := e.toEquiv
  -- Transport the auxiliary antitone order back to the standard order on `Fin N`.
  have hxComp : Antitone (xDown ∘ ρ) := by
    intro i j hij
    have hij' : @LE.le (Fin N) auxOrder.toLE (ρ i) (ρ j) := by
      change @LE.le (Fin N) auxOrder.toLE (e i) (e j)
      exact e.map_rel_iff'.2 hij
    exact hxAux hij'
  have hyComp : Antitone (yDown ∘ (ρ.trans τ)) := by
    intro i j hij
    have hij' : @LE.le (Fin N) auxOrder.toLE (ρ i) (ρ j) := by
      change @LE.le (Fin N) auxOrder.toLE (e i) (e j)
      exact e.map_rel_iff'.2 hij
    simpa [ρ] using hyAux hij'
  refine ⟨ρ, ?_, ?_⟩
  · -- The sorted tuple `xDown` is the unique antitone permutation of itself.
    have hxEq : xDown ∘ ρ = xDown ∘ Equiv.refl (Fin N) :=
      Tuple.unique_antitone hxComp (by simpa using hxAnti)
    simpa using hxEq
  · -- The same uniqueness argument forces the transported `yDown` tuple back to `yDown`.
    have hyEq : yDown ∘ (ρ.trans τ) = yDown ∘ Equiv.refl (Fin N) :=
      Tuple.unique_antitone hyComp (by simpa using hyAnti)
    simpa [Function.comp_assoc] using hyEq

/-- If `xDown` and `yDown` are antitone permutation representatives of `x` and `y`, their
dot product bounds the original dot product from above. -/
private theorem dotProduct_le_of_antitone_perm
    {N : ℕ} {x y xDown yDown : Fin N → ℝ}
    (hxDown : IsAntitonePerm x xDown)
    (hyDown : IsAntitonePerm y yDown) :
    dotProduct x y ≤ dotProduct xDown yDown := by
  rcases hxDown with ⟨hxAnti, σx, hxEq⟩
  rcases hyDown with ⟨hyAnti, σy, hyEq⟩
  let τ : Equiv.Perm (Fin N) := σx.trans σy.symm
  have hmono : Monovary xDown yDown := Antitone.monovary hxAnti hyAnti
  have hineq : dotProduct xDown (yDown ∘ τ) ≤ dotProduct xDown yDown := by
    have hineq' : ∑ i, xDown i * yDown (τ i) ≤ ∑ i, xDown i * yDown i :=
      hmono.sum_mul_comp_perm_le_sum_mul
    simpa [dotProduct, τ] using hineq'
  -- Rewrite the original inner product into the rearrangement form and apply mathlib's inequality.
  calc
    dotProduct x y = dotProduct xDown (yDown ∘ τ) := by
      simpa [τ] using dotProduct_eq_sorted_dotProduct_comp_perm hxEq hyEq
    _ ≤ dotProduct xDown yDown := hineq

/-- The dot product of `x` and `y` equals that of their antitone permutation representatives
`xDown` and `yDown` exactly when a single permutation realizes both representatives. -/
private theorem dotProduct_eq_iff_of_antitone_perm
    {N : ℕ} {x y xDown yDown : Fin N → ℝ}
    (hxDown : IsAntitonePerm x xDown)
    (hyDown : IsAntitonePerm y yDown) :
    dotProduct x y = dotProduct xDown yDown ↔
      ∃ σ : Equiv.Perm (Fin N),
        xDown = x ∘ σ ∧ yDown = y ∘ σ := by
  rcases hxDown with ⟨hxAnti, σx, hxEq⟩
  rcases hyDown with ⟨hyAnti, σy, hyEq⟩
  let τ : Equiv.Perm (Fin N) := σx.trans σy.symm
  constructor
  · intro hEq
    have hrewrite : dotProduct x y = dotProduct xDown (yDown ∘ τ) := by
      simpa [τ] using dotProduct_eq_sorted_dotProduct_comp_perm hxEq hyEq
    have hSortedEq : dotProduct xDown (yDown ∘ τ) = dotProduct xDown yDown := by
      rw [← hrewrite]
      exact hEq
    have hmono : Monovary xDown (yDown ∘ τ) := by
      have hxy : Monovary xDown yDown := Antitone.monovary hxAnti hyAnti
      have hSortedEq' : ∑ i, xDown i * yDown (τ i) = ∑ i, xDown i * yDown i := by
        simpa [dotProduct, τ] using hSortedEq
      exact (hxy.sum_mul_comp_perm_eq_sum_mul_iff).mp hSortedEq'
    -- The rearrangement equality case gives monovariance. Reordering within the first tuple's
    -- equal-value blocks then yields a common sorting permutation.
    obtain ⟨ρ, hxPres, hyPres⟩ :=
      exists_block_preserving_perm_of_monovary_sorted_comp hxAnti hyAnti τ hmono
    refine ⟨ρ.trans σx, ?_, ?_⟩
    · calc
        xDown = xDown ∘ ρ := hxPres.symm
        _ = x ∘ (ρ.trans σx) := by
          funext i
          simp [hxEq]
    · calc
        yDown = yDown ∘ τ ∘ ρ := hyPres.symm
        _ = y ∘ (ρ.trans σx) := by
          funext i
          simp [τ, hyEq, Function.comp_assoc]
  · rintro ⟨σ, hxPerm, hyPerm⟩
    -- A common permutation preserves the dot product, so the sorted and unsorted products agree.
    calc
      dotProduct x y = dotProduct (x ∘ σ) (y ∘ σ) :=
        (Equiv.sum_comp σ (fun i : Fin N => x i * y i)).symm
      _ = dotProduct xDown yDown := by
        simp [hxPerm, hyPerm]

/-- The Hardy–Littlewood–Pólya rearrangement inequality for finite real tuples: their dot product
is bounded above by the dot product of their decreasing rearrangements. -/
theorem dotProduct_le_descendingRearrangement
    {N : ℕ} {x y : Fin N → ℝ} :
    dotProduct x y ≤
      dotProduct (descendingRearrangement x) (descendingRearrangement y) := by
  exact dotProduct_le_of_antitone_perm
      (isAntitonePerm_descendingRearrangement x)
      (isAntitonePerm_descendingRearrangement y)

/-- Equality in the Hardy–Littlewood–Pólya rearrangement inequality holds exactly when a single
permutation sorts both real tuples in weakly decreasing order. -/
theorem dotProduct_eq_descendingRearrangement_iff
    {N : ℕ} {x y : Fin N → ℝ} :
    dotProduct x y =
        dotProduct (descendingRearrangement x) (descendingRearrangement y) ↔
      ∃ σ : Equiv.Perm (Fin N),
        descendingRearrangement x = x ∘ σ ∧
          descendingRearrangement y = y ∘ σ := by
  exact dotProduct_eq_iff_of_antitone_perm
      (isAntitonePerm_descendingRearrangement x)
      (isAntitonePerm_descendingRearrangement y)

end

end
