/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Permutahedron.SubsetSum
public import ReasLib.Order.Submodular
import Mathlib.Analysis.Convex.KreinMilman
import ReasLib.Optimization.SubmodularPolyhedron.Vertices

/-!
# Subset-sum descriptions of the permutahedron

A vector belongs to the permutahedron of `(1, …, n)` exactly when its total
sum is `(n + 1).choose 2` and every subset of `k` coordinates has sum at
least `(k + 1).choose 2`. Taking complements gives an equivalent system
of upper bounds. The proof uses the submodular rank function that assigns
each subset the sum of the largest entries of the corresponding size.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

open scoped BigOperators Matrix

namespace Permutahedron

variable {n : ℕ} {x : Fin n → ℝ}

/-- With the prescribed total sum, the lower bound on each complement gives an upper bound
on the original subset sum. -/
private theorem subset_sum_upper_bounds_of_lower_bounds
    (htotal : ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ))
    (hlower : ∀ S : Finset (Fin n),
      (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ i ∈ S, x i) :
    ∀ S : Finset (Fin n),
      ∑ i ∈ S, x i ≤
        (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (n - S.card + 1) 2 : ℝ) := by
  intro S
  have hcompl :
      (Nat.choose (Sᶜ.card + 1) 2 : ℝ) ≤ ∑ i ∈ Sᶜ, x i :=
    hlower Sᶜ
  have hsum :
      ∑ i ∈ S, x i + ∑ i ∈ Sᶜ, x i = (Nat.choose (n + 1) 2 : ℝ) := by
    rw [Finset.sum_add_sum_compl]
    exact htotal
  have hupper :
      ∑ i ∈ S, x i ≤
        (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (Sᶜ.card + 1) 2 : ℝ) := by
    linarith
  simpa [Finset.card_compl, Fintype.card_fin] using hupper

/-- With the prescribed total sum, the upper bound on each complement gives a lower bound
on the original subset sum. -/
private theorem subset_sum_lower_bounds_of_upper_bounds
    (htotal : ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ))
    (hupper : ∀ S : Finset (Fin n),
      ∑ i ∈ S, x i ≤
        (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (n - S.card + 1) 2 : ℝ)) :
    ∀ S : Finset (Fin n),
      (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ i ∈ S, x i := by
  intro S
  have hcard : n - Sᶜ.card = S.card := by
    have hcard' : S.card + Sᶜ.card = n := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    exact (Nat.eq_sub_of_add_eq hcard').symm
  have hcompl :
      ∑ i ∈ Sᶜ, x i ≤
        (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (S.card + 1) 2 : ℝ) := by
    simpa [hcard] using hupper Sᶜ
  have hsum :
      ∑ i ∈ S, x i + ∑ i ∈ Sᶜ, x i = (Nat.choose (n + 1) 2 : ℝ) := by
    rw [Finset.sum_add_sum_compl]
    exact htotal
  linarith

/-- The upper rank of a subset `S` of coordinates is the sum of the largest `S.card` entries
of `(1, …, n)`. Its submodular polyhedron imposes the subset-sum upper bounds. -/
@[expose] public def upperRank (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (n - S.card + 1) 2 : ℝ)

/-- The integer-valued upper rank is the difference of the full and complementary triangular
numbers. -/
private def permutahedron_upper_rank_int (n : ℕ) (S : Finset (Fin n)) : ℤ :=
  (Nat.choose (n + 1) 2 : ℤ) - (Nat.choose (n - S.card + 1) 2 : ℤ)

/-- Casting the integer-valued upper rank to the reals gives `upperRank`. -/
private theorem permutahedron_upper_rank_int_cast (n : ℕ) (S : Finset (Fin n)) :
    (permutahedron_upper_rank_int n S : ℝ) = upperRank n S := by
  -- Both formulas are the same cardinality expression, just viewed in different coefficient
  -- rings.
  simp [permutahedron_upper_rank_int, upperRank]

/-- A greedy prefix of length at most `n` has that length as its cardinality. -/
private theorem submodularGreedyPrefix_card {n r : ℕ} (hr : r ≤ n) :
    (submodularGreedyPrefix n r).card = r := by
  -- Count the indices below `r` by the standard filtered-`Fin` cardinality formula.
  simpa [submodularGreedyPrefix, Nat.min_eq_right hr] using
    (Fin.card_filter_val_lt (n := n) (m := r))

/-- The upper rank is strictly subadditive on two disjoint nonempty sets. -/
private theorem permutahedronUpperRank_strictUnion_of_disjoint
    {n : ℕ} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    upperRank n (S ∪ T) <
      upperRank n S + upperRank n T := by
  let a := S.card
  let b := T.card
  let m := n - (a + b)
  have hcard_union : (S ∪ T).card = a + b := by
    simpa [a, b] using Finset.card_union_of_disjoint hdisj
  have hab_le : a + b ≤ n := by
    rw [← hcard_union]
    simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ T)
  have hnS : n - S.card = m + b := by
    unfold m a b
    omega
  have hnT : n - T.card = m + a := by
    unfold m a b
    omega
  have hnUnion : n - (S ∪ T).card = m := by
    rw [hcard_union]
  have hn : n = m + a + b := by
    unfold m
    omega
  have hgap :
      upperRank n S + upperRank n T -
          upperRank n (S ∪ T) = (a : ℝ) * b := by
    -- Expanding triangular numbers exhibits the positive cross term `a * b`.
    simp only [upperRank, hnS, hnT, hnUnion]
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two,
      Nat.cast_choose_two]
    push_cast
    rw [hn]
    push_cast
    ring
  have ha_pos : 0 < (a : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hS)
  have hb_pos : 0 < (b : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hT)
  -- The positive gap gives the required strict inequality.
  nlinarith

/-- A laminar family of tight sets for the upper rank with linearly independent incidence
vectors consists of distinct nonempty sets forming a chain. -/
private theorem activeLaminarIndependentFamily_isChain
    {n : ℕ} {y : Fin n → ℝ} {T : Fin n → Finset (Fin n)}
    (hy : y ∈ submodularPolyhedron (upperRank n))
    (hlaminar : Finset.IsLaminar (Finset.univ.image T))
    (hactive : ∀ i, (T i).sum y = upperRank n (T i))
    (hlinear : LinearIndependent ℝ
      (fun i : Fin n ↦ fun j ↦ if j ∈ T i then (1 : ℝ) else 0)) :
    (∀ i, (T i).Nonempty) ∧ Function.Injective T ∧
      ∀ i j, T i ⊆ T j ∨ T j ⊆ T i := by
  have hnonempty : ∀ i, (T i).Nonempty := by
    intro i
    by_contra hi
    have hi_empty : T i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    have hrow_ne := hlinear.ne_zero i
    -- An empty active set would contribute the zero incidence vector.
    apply hrow_ne
    funext j
    simp [hi_empty]
  have hinjective : Function.Injective T := by
    intro i j hij
    apply hlinear.injective
    -- Equal supports have equal incidence vectors, so independence identifies their indices.
    funext k
    simp [hij]
  refine ⟨hnonempty, hinjective, ?_⟩
  intro i j
  by_cases hinter : (T i ∩ T j).Nonempty
  · -- Laminarity resolves intersecting members of the family.
    exact hlaminar
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) hinter
  · have hinter_empty : T i ∩ T j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hinter
    have hdisj : Disjoint (T i) (T j) := Finset.disjoint_iff_inter_eq_empty.mpr hinter_empty
    have hstrict := permutahedronUpperRank_strictUnion_of_disjoint hdisj
      (hnonempty i) (hnonempty j)
    have hfeasible := hy (T i ∪ T j)
    have hsum_union : (T i ∪ T j).sum y = (T i).sum y + (T j).sum y :=
      Finset.sum_union hdisj
    rw [hsum_union, hactive i, hactive j] at hfeasible
    -- Two disjoint nonempty tight rows contradict strict subadditivity of the rank.
    exact False.elim ((not_le_of_gt hstrict) hfeasible)

/-- Subtracting one from the cardinality of a nonempty subset of `Fin n` gives a value below
`n`. -/
private theorem nonemptyFinset_card_sub_one_lt {n : ℕ} (S : Finset (Fin n))
    (hS : S.Nonempty) : S.card - 1 < n := by
  have hcard_le : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS
  omega

/-- Subtracting one from a `Fin n` value still gives a natural number below `n`. -/
private theorem finPredIndex_isLt {n : ℕ} (k : Fin n) : k.1 - 1 < n := by
  omega

/-- The predecessor index on `Fin n`, with zero fixed at zero. -/
private def finPredIndex {n : ℕ} (k : Fin n) : Fin n :=
  ⟨k.1 - 1, finPredIndex_isLt k⟩

/-- A chain of `n` distinct nonempty subsets of `Fin n` can be put in greedy prefix order
by permuting the family indices and the ground set. -/
private theorem existsPerm_map_greedyPrefix_eq_of_chain
    {n : ℕ} {T : Fin n → Finset (Fin n)}
    (hnonempty : ∀ i, (T i).Nonempty)
    (hinjective : Function.Injective T)
    (hchain : ∀ i j, T i ⊆ T j ∨ T j ⊆ T i) :
    ∃ τ π : Equiv.Perm (Fin n), ∀ k,
      T (τ k) = (submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding := by
  classical
  let rankIndex : Fin n → Fin n := fun i ↦
    ⟨(T i).card - 1, nonemptyFinset_card_sub_one_lt (T i) (hnonempty i)⟩
  have hrank_injective : Function.Injective rankIndex := by
    intro i j hij
    have hcard_sub : (T i).card - 1 = (T j).card - 1 := congrArg Fin.val hij
    have hcard : (T i).card = (T j).card := by
      have hi_pos : 0 < (T i).card := Finset.card_pos.mpr (hnonempty i)
      have hj_pos : 0 < (T j).card := Finset.card_pos.mpr (hnonempty j)
      omega
    rcases hchain i j with hij_subset | hji_subset
    · have hcard_le : (T j).card ≤ (T i).card := hcard.ge
      exact hinjective (Finset.eq_of_subset_of_card_le hij_subset hcard_le)
    · have hcard_le : (T i).card ≤ (T j).card := hcard.le
      exact hinjective (Finset.eq_of_subset_of_card_le hji_subset hcard_le).symm
  have hrank_bijective : Function.Bijective rankIndex :=
    Finite.injective_iff_bijective.mp hrank_injective
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective rankIndex hrank_bijective
  let C : Fin n → Finset (Fin n) := fun k ↦ T (τ.symm k)
  have hCcard : ∀ k, (C k).card = k.1 + 1 := by
    intro k
    have hrank_apply : rankIndex (τ.symm k) = k := by
      exact τ.apply_symm_apply k
    have hsub : (T (τ.symm k)).card - 1 = k.1 := congrArg Fin.val hrank_apply
    have hpos : 0 < (T (τ.symm k)).card := Finset.card_pos.mpr (hnonempty _)
    have hcard : (T (τ.symm k)).card = k.1 + 1 := by
      omega
    simpa [C] using hcard
  have hCmono : ∀ {i j}, i ≤ j → C i ⊆ C j := by
    intro i j hij
    rcases hchain (τ.symm i) (τ.symm j) with hforward | hreverse
    · exact hforward
    · have hcard_le : (C i).card ≤ (C j).card := by
        rw [hCcard i, hCcard j]
        omega
      have heq : C j = C i := by
        exact Finset.eq_of_subset_of_card_le hreverse hcard_le
      exact heq.symm.subset
  let prior : Fin n → Finset (Fin n) := fun k ↦
    (submodularGreedyPrefix n k.1).biUnion C
  have hprior_subset : ∀ k, prior k ⊆ C k := by
    intro k z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hiz⟩
    have hik : i ≤ k := by
      rw [mem_submodularGreedyPrefix_iff] at hi
      omega
    exact hCmono hik hiz
  have hprior_card_le : ∀ k, (prior k).card ≤ k.1 := by
    intro k
    by_cases hk : k.1 = 0
    · have hprefix_empty : submodularGreedyPrefix n k.1 = ∅ := by
        ext i
        simp [mem_submodularGreedyPrefix_iff, hk]
      simp [prior, hprefix_empty]
    · have hprior_pred : prior k ⊆ C (finPredIndex k) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨i, hi, hiz⟩
        have hipred : i ≤ finPredIndex k := by
          rw [mem_submodularGreedyPrefix_iff] at hi
          change i.1 ≤ k.1 - 1
          omega
        exact hCmono hipred hiz
      have hcard_le := Finset.card_le_card hprior_pred
      rw [hCcard (finPredIndex k)] at hcard_le
      change (prior k).card ≤ k.1
      change (prior k).card ≤ k.1 - 1 + 1 at hcard_le
      omega
  have hfresh : ∀ k, ∃ z, z ∈ C k ∧ z ∉ prior k := by
    intro k
    have hcard_lt : (prior k).card < (C k).card := by
      rw [hCcard k]
      exact Nat.lt_succ_of_le (hprior_card_le k)
    exact Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  let p : Fin n → Fin n := fun k ↦ Classical.choose (hfresh k)
  have hp_mem : ∀ k, p k ∈ C k := by
    intro k
    exact (Classical.choose_spec (hfresh k)).1
  have hp_not_prior : ∀ k, p k ∉ prior k := by
    intro k
    exact (Classical.choose_spec (hfresh k)).2
  have hp_injective : Function.Injective p := by
    intro i j hij
    rcases lt_trichotomy i j with hij_lt | hij_eq | hji_lt
    · have hpi_prior : p i ∈ prior j := by
        apply Finset.mem_biUnion.mpr
        refine ⟨i, ?_, hp_mem i⟩
        simpa [mem_submodularGreedyPrefix_iff] using hij_lt
      exact False.elim (hp_not_prior j (hij ▸ hpi_prior))
    · exact hij_eq
    · have hpj_prior : p j ∈ prior i := by
        apply Finset.mem_biUnion.mpr
        refine ⟨j, ?_, hp_mem j⟩
        simpa [mem_submodularGreedyPrefix_iff] using hji_lt
      exact False.elim (hp_not_prior i (hij.symm ▸ hpj_prior))
  have hp_bijective : Function.Bijective p := Finite.injective_iff_bijective.mp hp_injective
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective p hp_bijective
  have hprefix : ∀ k,
      C k = (submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding := by
    intro k
    have hmap_subset :
        (submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding ⊆ C k := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨i, hi, rfl⟩
      have hik : i ≤ k := by
        rw [mem_submodularGreedyPrefix_iff] at hi
        omega
      simpa [π] using hCmono hik (hp_mem i)
    have hcard_le :
        (C k).card ≤ ((submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding).card := by
      rw [Finset.card_map, hCcard k,
        submodularGreedyPrefix_card (Nat.succ_le_of_lt k.2)]
    exact (Finset.eq_of_subset_of_card_le hmap_subset hcard_le).symm
  refine ⟨τ.symm, π, ?_⟩
  intro k
  simpa [C] using hprefix k

/-- Tightness on the permuted greedy prefixes gives the corresponding prefix-sum equalities
for the permuted vector. -/
private theorem tightGreedyPrefix_sum
    {n : ℕ} {x : Fin n → ℝ} {T : Fin n → Finset (Fin n)}
    (π : Equiv.Perm (Fin n))
    (hprefix : ∀ k,
      T k = (submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding)
    (hactive : ∀ k, (T k).sum x = upperRank n (T k)) :
    ∀ r, r ≤ n →
      (submodularGreedyPrefix n r).sum (x ∘ π) =
        upperRank n (submodularGreedyPrefix n r) := by
  classical
  intro r hr
  by_cases hr_zero : r = 0
  · subst r
    simp [submodularGreedyPrefix, upperRank]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_zero
    have hk_lt : r - 1 < n := by
      omega
    let k : Fin n := ⟨r - 1, hk_lt⟩
    have hkr : k.1 + 1 = r := by
      simp only [k]
      omega
    have htight := hactive k
    rw [hprefix k] at htight
    -- Reindex the mapped set and use that the rank depends only on cardinality.
    simpa [Finset.sum_map, Function.comp_apply, upperRank, hkr] using htight

/-- Consecutive values of the upper rank along the greedy-prefix chain differ by the next
descending coordinate. -/
private theorem permutahedronUpperRank_greedyPrefix_succ_sub
    {n : ℕ} (k : Fin n) :
    upperRank n (submodularGreedyPrefix n (k.1 + 1)) -
        upperRank n (submodularGreedyPrefix n k.1) =
      (n - k.1 : ℕ) := by
  let m := n - (k.1 + 1)
  have hcurrent : n - (k.1 + 1) + 1 = m + 1 := by
    rfl
  have hprevious : n - k.1 + 1 = m + 2 := by
    unfold m
    omega
  have hremaining : n - k.1 = m + 1 := by
    unfold m
    omega
  -- Cardinality normalization reduces the rank increment to a triangular-number difference.
  rw [upperRank, upperRank,
    submodularGreedyPrefix_card (Nat.succ_le_of_lt k.2),
    submodularGreedyPrefix_card (Nat.le_of_lt k.2), hcurrent, hprevious,
    Nat.cast_choose_two]
  simp_rw [Nat.cast_choose_two]
  push_cast
  rw [hremaining]
  push_cast
  ring

/-- Tightness on every member of a permuted greedy-prefix chain forces the point to be a
permutation vertex of the permutahedron. -/
private theorem mem_permutahedronVertices_of_tightPrefixChain
    {n : ℕ} {x : Fin n → ℝ} {T : Fin n → Finset (Fin n)}
    (π : Equiv.Perm (Fin n))
    (hprefix : ∀ k,
      T k = (submodularGreedyPrefix n (k.1 + 1)).map π.toEmbedding)
    (hactive : ∀ k, (T k).sum x = upperRank n (T k)) :
    x ∈ permutahedron_vertices n := by
  classical
  have hprefix_sum := tightGreedyPrefix_sum π hprefix hactive
  have hcoordinate : ∀ k : Fin n, x (π k) = (n - k.1 : ℕ) := by
    intro k
    have hcurrent := hprefix_sum (k.1 + 1) (Nat.succ_le_of_lt k.2)
    have hprevious := hprefix_sum k.1 (Nat.le_of_lt k.2)
    have hk_not_mem : k ∉ submodularGreedyPrefix n k.1 := by
      simp [mem_submodularGreedyPrefix_iff]
    have hsum_succ :
        (submodularGreedyPrefix n (k.1 + 1)).sum (x ∘ π) =
          x (π k) + (submodularGreedyPrefix n k.1).sum (x ∘ π) := by
      rw [SubmodularPolyhedron.prefix_succ_eq_insert k,
        Finset.sum_insert hk_not_mem]
      rfl
    have hrank_diff := permutahedronUpperRank_greedyPrefix_succ_sub k
    -- Subtract consecutive tight prefix equations to isolate the newly entered coordinate.
    rw [hsum_succ] at hcurrent
    linarith
  refine mem_permutahedron_vertices_iff.mpr ⟨π.symm.trans Fin.revPerm, ?_⟩
  funext i
  let k : Fin n := π.symm i
  have hki : π k = i := π.apply_symm_apply i
  have hvalue : x (π k) = (n - k.1 : ℕ) := hcoordinate k
  have hreverse : n - k.1 = k.rev.1 + 1 := by
    simp only [Fin.val_rev]
    omega
  calc
    x i = x (π k) := congrArg x hki.symm
    _ = (n - k.1 : ℕ) := hvalue
    _ = ascending_vector n ((π.symm.trans Fin.revPerm) i) := by
      simp [ascending_vector, Equiv.trans_apply, k, hreverse]

/-- The real upper rank of the permutahedron is submodular on subsets of `Fin n`. -/
public theorem upperRank_submodular (n : ℕ) :
    Submodular (upperRank n) := by
  intro S T
  let a : ℕ := (S \ T).card
  let b : ℕ := (T \ S).card
  let m : ℕ := n - (S ∪ T).card
  have h_union_from_S : a + T.card = (S ∪ T).card := by
    simpa [a, Finset.union_comm, add_comm] using Finset.card_sdiff_add_card S T
  have h_union_from_T : b + S.card = (S ∪ T).card := by
    simpa [b, add_comm, Finset.union_comm] using Finset.card_sdiff_add_card T S
  have h_card_S : (S ∩ T).card + a = S.card := by
    -- Split `S` into its intersection with `T` and its complement within `S`.
    simp [a]
  have h_card_T : (S ∩ T).card + b = T.card := by
    simpa [b, Finset.inter_comm] using Finset.card_inter_add_card_sdiff T S
  have h_union_le : (S ∪ T).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ T)
  have hS : n - S.card = m + b := by
    -- Express the complement of `S` inside `Fin n` as the complement of `S ∪ T` plus `T \ S`.
    unfold m
    omega
  have hT : n - T.card = m + a := by
    -- The symmetric cardinality computation gives the complement size for `T`.
    unfold m
    omega
  have hInter : n - (S ∩ T).card = m + a + b := by
    -- The complement of the intersection splits into the outside of the union and both strict
    -- differences.
    have hInter' : n - (S ∩ T).card = (n - S.card) + a := by
      omega
    calc
      n - (S ∩ T).card = (n - S.card) + a := hInter'
      _ = (m + b) + a := by rw [hS]
      _ = m + a + b := by omega
  have hchoose :
      (Nat.choose (m + b + 1) 2 : ℝ) + (Nat.choose (m + a + 1) 2 : ℝ) ≤
        (Nat.choose (m + a + b + 1) 2 : ℝ) + (Nat.choose (m + 1) 2 : ℝ) := by
    have hdiff :
        ((Nat.choose (m + a + b + 1) 2 : ℝ) + (Nat.choose (m + 1) 2 : ℝ)) -
            ((Nat.choose (m + b + 1) 2 : ℝ) + (Nat.choose (m + a + 1) 2 : ℝ)) =
          (a : ℝ) * b := by
      -- After rewriting triangular numbers as quadratic polynomials, the gap is exactly `a * b`.
      rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
      push_cast
      ring
    have hdiff_nonneg :
        0 ≤ ((Nat.choose (m + a + b + 1) 2 : ℝ) + (Nat.choose (m + 1) 2 : ℝ)) -
          ((Nat.choose (m + b + 1) 2 : ℝ) + (Nat.choose (m + a + 1) 2 : ℝ)) := by
      rw [hdiff]
      positivity
    linarith
  have hsubmodular_shape :
      ((Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (m + a + b + 1) 2 : ℝ)) +
          ((Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (m + 1) 2 : ℝ)) ≤
        ((Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (m + b + 1) 2 : ℝ)) +
          ((Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (m + a + 1) 2 : ℝ)) := by
    -- Once the common constant cancels, this is exactly the triangular-number inequality above.
    linarith
  -- The cardinality decomposition of a crossing pair gives submodularity.
  simpa [upperRank, hS, hT, hInter, m, add_assoc, add_left_comm, add_comm]
    using hsubmodular_shape

/-- The integer-valued upper-rank function is also submodular. -/
private theorem permutahedron_upper_rank_int_submodular (n : ℕ) :
    Submodular (permutahedron_upper_rank_int n) := by
  intro S T
  -- Transfer submodularity from the real-valued rank to the integer-valued rank.
  have hreal :
      ((permutahedron_upper_rank_int n (S ∩ T) : ℝ) +
          (permutahedron_upper_rank_int n (S ∪ T) : ℝ)) ≤
        ((permutahedron_upper_rank_int n S : ℝ) +
          (permutahedron_upper_rank_int n T : ℝ)) := by
    simpa [permutahedron_upper_rank_int_cast] using upperRank_submodular n S T
  exact_mod_cast hreal

/-- The subset-sum upper bounds and the prescribed total sum place every coordinate in
`[1, n]`. -/
private theorem coordinate_bounds_of_subset_sum_upper_bounds_and_total_sum
    (htotal : ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ))
    (hupper : ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ upperRank n S)
    (i : Fin n) :
    1 ≤ x i ∧ x i ≤ (n : ℝ) := by
  have hupper' :
      ∀ S : Finset (Fin n),
        ∑ i ∈ S, x i ≤
          (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (n - S.card + 1) 2 : ℝ) := by
    -- Expand the rank into the difference of triangular numbers.
    intro S
    simpa [upperRank] using hupper S
  have hlower :
      ∀ S : Finset (Fin n), (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ j ∈ S, x j :=
    subset_sum_lower_bounds_of_upper_bounds htotal hupper'
  constructor
  · -- The singleton lower bound gives the universal lower coordinate bound.
    simpa using hlower ({i} : Finset (Fin n))
  · -- The singleton upper bound gives the universal upper coordinate bound.
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le i.1) i.2
    have hnat : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    have hcast : (Nat.choose (n + 1) 2 : ℝ) = (Nat.choose n 2 : ℝ) + n := by
      exact_mod_cast hnat
    have hcard : n - ({i} : Finset (Fin n)).card + 1 = n := by
      simpa using Nat.succ_pred_eq_of_pos hn
    have hsingleton_rank : upperRank n ({i} : Finset (Fin n)) = (n : ℝ) := by
      -- The singleton upper-rank constant simplifies to the top coordinate `n`.
      rw [upperRank, hcard, hcast]
      ring
    have hi := hupper ({i} : Finset (Fin n))
    -- Normalize the singleton upper bound to the closed form `x i ≤ n`.
    simpa [hsingleton_rank] using hi

/-- The set of vectors satisfying every subset-sum upper bound and the prescribed total sum. -/
private def permutahedron_upper_feasible_set (n : ℕ) : Set (Fin n → ℝ) :=
  {y |
    (∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S) ∧
      ∑ i, y i = (Nat.choose (n + 1) 2 : ℝ)}

/-- The upper rank of the full coordinate set is the triangular total sum. -/
public theorem upperRank_univ (n : ℕ) :
    upperRank n (Finset.univ : Finset (Fin n)) =
      (Nat.choose (n + 1) 2 : ℝ) := by
  -- The complement term vanishes because the full set has cardinality `n`.
  simp [upperRank]

/-- The subset-sum upper bounds and total-sum equality define the full-set face of the
upper-rank polyhedron. -/
private theorem permutahedron_upper_feasible_set_eq_top_face (n : ℕ) :
    permutahedron_upper_feasible_set n =
      face_set (submodularPolyhedron (upperRank n))
        (subsetSumIndicator (Finset.univ : Finset (Fin n)))
        (Nat.choose (n + 1) 2 : ℝ) := by
  ext y
  rw [mem_face_set_iff, mem_submodularPolyhedron_iff]
  constructor
  · rintro ⟨hy_upper, hy_total⟩
    refine ⟨hy_upper, ?_⟩
    -- The total-sum equation is the active `Finset.univ` row of the face description.
    simpa [dot_subsetSumIndicator_eq_sum] using hy_total
  · rintro ⟨hy_upper, hy_total⟩
    refine ⟨hy_upper, ?_⟩
    -- Rewriting the active `Finset.univ` row recovers the original feasible-set equation.
    simpa [dot_subsetSumIndicator_eq_sum] using hy_total

/-- The linear functional summing the coordinates indexed by `S`. -/
private def subset_sum_linearMap {n : ℕ} (S : Finset (Fin n)) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ S, LinearMap.proj i

/-- The total-coordinate-sum linear functional on `Fin n → ℝ`. -/
private def total_coordinate_sum_linearMap (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, LinearMap.proj i

/-- Every point of the set defined by the subset-sum upper bounds and prescribed total lies in the box
`[1, n]^n`. -/
private theorem permutahedron_upper_feasible_set_subset_Icc (n : ℕ) :
    permutahedron_upper_feasible_set n ⊆
      Set.Icc (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (n : ℝ)) := by
  intro y hy
  rcases hy with ⟨hy_upper, hy_total⟩
  constructor
  · -- Read the lower coordinate bounds from the singleton subset inequalities.
    intro i
    exact (coordinate_bounds_of_subset_sum_upper_bounds_and_total_sum hy_total hy_upper i).1
  · -- Read the upper coordinate bounds from the same singleton computation.
    intro i
    exact (coordinate_bounds_of_subset_sum_upper_bounds_and_total_sum hy_total hy_upper i).2

/-- The set defined by the subset-sum upper bounds and prescribed total is closed. -/
private theorem permutahedron_upper_feasible_set_isClosed (n : ℕ) :
    IsClosed (permutahedron_upper_feasible_set n) := by
  let c : ℝ := (Nat.choose (n + 1) 2 : ℝ)
  let totalMap : (Fin n → ℝ) →ₗ[ℝ] ℝ := total_coordinate_sum_linearMap n
  have hupper_closed :
      IsClosed {y : Fin n → ℝ |
        ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} := by
    -- Each subset inequality is a closed halfspace, so their intersection is closed.
    have hset :
        {y : Fin n → ℝ |
          ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} =
          ⋂ S : Finset (Fin n), {y : Fin n → ℝ |
            ∑ i ∈ S, y i ≤ upperRank n S} := by
      ext y
      simp
    rw [hset]
    refine isClosed_iInter fun S ↦ ?_
    let subMap : (Fin n → ℝ) →ₗ[ℝ] ℝ := subset_sum_linearMap S
    have hpre :
        {y : Fin n → ℝ | ∑ i ∈ S, y i ≤ upperRank n S} =
          subMap ⁻¹' Set.Iic (upperRank n S) := by
      ext y
      simp [subMap, subset_sum_linearMap]
    rw [hpre]
    exact isClosed_Iic.preimage subMap.continuous_of_finiteDimensional
  have htotal_closed :
      IsClosed {y : Fin n → ℝ | ∑ i, y i = c} := by
    -- The affine-hull equation is the preimage of a singleton under a linear map.
    have hpre :
        {y : Fin n → ℝ | ∑ i, y i = c} = totalMap ⁻¹' ({c} : Set ℝ) := by
      ext y
      simp [totalMap, total_coordinate_sum_linearMap]
    rw [hpre]
    exact isClosed_singleton.preimage totalMap.continuous_of_finiteDimensional
  -- Unfold the feasible set into the intersection of the closed inequality family and the closed
  -- total-sum hyperplane.
  change IsClosed
    ({y : Fin n → ℝ |
      ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} ∩
      {y : Fin n → ℝ | ∑ i, y i = c})
  exact hupper_closed.inter htotal_closed

/-- The set defined by the subset-sum upper bounds and prescribed total is convex. -/
private theorem permutahedron_upper_feasible_set_convex (n : ℕ) :
    Convex ℝ (permutahedron_upper_feasible_set n) := by
  let c : ℝ := (Nat.choose (n + 1) 2 : ℝ)
  let totalMap : (Fin n → ℝ) →ₗ[ℝ] ℝ := total_coordinate_sum_linearMap n
  have hupper_convex :
      Convex ℝ {y : Fin n → ℝ |
        ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} := by
    -- Each subset inequality defines a convex halfspace, and convexity survives intersections.
    have hset :
        {y : Fin n → ℝ |
          ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} =
          ⋂ S : Finset (Fin n), {y : Fin n → ℝ |
            ∑ i ∈ S, y i ≤ upperRank n S} := by
      ext y
      simp
    rw [hset]
    refine convex_iInter fun S ↦ ?_
    let subMap : (Fin n → ℝ) →ₗ[ℝ] ℝ := subset_sum_linearMap S
    have hpre :
        {y : Fin n → ℝ | ∑ i ∈ S, y i ≤ upperRank n S} =
          subMap ⁻¹' Set.Iic (upperRank n S) := by
      ext y
      simp [subMap, subset_sum_linearMap]
    rw [hpre]
    exact (convex_Iic (upperRank n S)).linear_preimage subMap
  have htotal_convex :
      Convex ℝ {y : Fin n → ℝ | ∑ i, y i = c} := by
    -- The affine-hull equation is the preimage of a convex singleton.
    have hpre :
        {y : Fin n → ℝ | ∑ i, y i = c} = totalMap ⁻¹' ({c} : Set ℝ) := by
      ext y
      simp [totalMap, total_coordinate_sum_linearMap]
    rw [hpre]
    exact (convex_singleton c).linear_preimage totalMap
  -- Intersect the convex inequality region with the convex total-sum hyperplane.
  change Convex ℝ
    ({y : Fin n → ℝ |
      ∀ S : Finset (Fin n), ∑ i ∈ S, y i ≤ upperRank n S} ∩
      {y : Fin n → ℝ | ∑ i, y i = c})
  exact hupper_convex.inter htotal_convex

/-- The set defined by the subset-sum upper bounds and prescribed total is compact. -/
private theorem permutahedron_upper_feasible_set_isCompact (n : ℕ) :
    IsCompact (permutahedron_upper_feasible_set n) := by
  -- Closedness plus the coordinate box from the singleton bounds yields compactness.
  refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact
      (Set.Icc (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (n : ℝ)))) ?_ ?_
  · exact permutahedron_upper_feasible_set_isClosed n
  · exact permutahedron_upper_feasible_set_subset_Icc n

/-- The `Finset.univ` inequality is valid on the ambient upper-rank
polyhedron. -/
private theorem upper_rank_univ_is_valid_inequality (n : ℕ) :
    is_valid_inequality (submodularPolyhedron (upperRank n))
      (subsetSumIndicator (Finset.univ : Finset (Fin n)))
      (Nat.choose (n + 1) 2 : ℝ) := by
  rw [is_valid_inequality_iff]
  intro y hy
  have hy_univ := (mem_submodularPolyhedron_iff.mp hy) (Finset.univ : Finset (Fin n))
  simpa [upperRank_univ, dot_subsetSumIndicator_eq_sum] using hy_univ

/-- An extreme point of the top equality face is already an extreme
point of the ambient upper-rank polyhedron. -/
private theorem upper_face_extreme_point_is_ambient_extreme_point
    {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (permutahedron_upper_feasible_set n).extremePoints ℝ) :
    x ∈ (submodularPolyhedron (upperRank n)).extremePoints ℝ := by
  rw [permutahedron_upper_feasible_set_eq_top_face] at hx
  have hface_exposed :
      IsExposed ℝ (submodularPolyhedron (upperRank n))
        (face_set (submodularPolyhedron (upperRank n))
          (subsetSumIndicator (Finset.univ : Finset (Fin n)))
          (Nat.choose (n + 1) 2 : ℝ)) := by
    -- The full-set equality row is a valid inequality, so its equality slice is an exposed face.
    exact isExposed_face_set_of_valid_inequality (upper_rank_univ_is_valid_inequality n)
  -- Extreme points of an exposed face remain extreme in the ambient polyhedron.
  exact hface_exposed.isExtreme.extremePoints_subset_extremePoints hx

/-- An extreme point of the set defined by the subset-sum upper bounds and prescribed total
already lies in the ambient upper-rank polyhedron. -/
private theorem extreme_point_of_upper_feasible_set_mem_upper_polyhedron
    {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (permutahedron_upper_feasible_set n).extremePoints ℝ) :
    x ∈ submodularPolyhedron (upperRank n) := by
  rw [permutahedron_upper_feasible_set_eq_top_face] at hx
  -- Extreme points lie in the face itself, hence in the ambient polyhedron component.
  exact (mem_face_set_iff.mp (extremePoints_subset hx)).1

/-- An extreme point of the set defined by the subset-sum upper bounds and prescribed total is
tight on the full-set equality row. -/
private theorem extreme_point_of_upper_feasible_set_total_sum
    {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (permutahedron_upper_feasible_set n).extremePoints ℝ) :
    ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ) := by
  rw [permutahedron_upper_feasible_set_eq_top_face] at hx
  have hx_tight : subsetSumIndicator (Finset.univ : Finset (Fin n)) ⬝ᵥ x =
      (Nat.choose (n + 1) 2 : ℝ) :=
    (mem_face_set_iff.mp (extremePoints_subset hx)).2
  -- Expanding the full-set indicator turns the active face equation back into the total-sum form.
  simpa [dot_subsetSumIndicator_eq_sum] using hx_tight

/-- The extreme points of the upper-rank polyhedron on the total-sum equality face are
permutation vertices and belong to the permutahedron. -/
private theorem extreme_point_of_upper_feasible_set_mem_permutahedron
    {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (permutahedron_upper_feasible_set n).extremePoints ℝ) :
    x ∈ permutahedron n := by
  -- Find a laminar family of tight inequalities in the ambient upper-rank polyhedron.
  have hx_poly : x ∈ submodularPolyhedron (upperRank n) :=
    extreme_point_of_upper_feasible_set_mem_upper_polyhedron hx
  have hx_ambient :
      x ∈ (submodularPolyhedron (upperRank n)).extremePoints ℝ :=
    upper_face_extreme_point_is_ambient_extreme_point hx
  have hsubmodular : Submodular (upperRank n) :=
    upperRank_submodular n
  obtain ⟨T, hlaminar, hactive, hlinear⟩ :=
    SubmodularPolyhedron.exists_laminar_tight_family_of_extremePoint
      (upperRank n) hsubmodular hx_ambient
  obtain ⟨hnonempty, hinjective, hchain⟩ :=
    activeLaminarIndependentFamily_isChain hx_poly hlaminar hactive hlinear
  obtain ⟨τ, π, hprefix⟩ :=
    existsPerm_map_greedyPrefix_eq_of_chain hnonempty hinjective hchain
  have hvertex : x ∈ permutahedron_vertices n := by
    -- Normalize the active chain to permuted prefixes and telescope its tight equalities.
    exact mem_permutahedronVertices_of_tightPrefixChain π hprefix
      (fun k ↦ hactive (τ k))
  -- A permutation vertex belongs to the convex hull defining the permutahedron.
  rw [permutahedron_eq_convexHull]
  exact subset_convexHull ℝ (permutahedron_vertices n) hvertex

/-- A vector satisfying every subset-sum upper bound and the prescribed total sum belongs
to the permutahedron. -/
private theorem mem_permutahedron_of_subset_sum_upper_bounds_and_total_sum
    (htotal : ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ))
    (hupper : ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ upperRank n S) :
    x ∈ permutahedron n := by
  have hx_mem : x ∈ permutahedron_upper_feasible_set n := by
    -- Bundle the upper bounds and the total-sum equality into one feasible-set membership fact.
    exact ⟨hupper, htotal⟩
  have hcompact : IsCompact (permutahedron_upper_feasible_set n) :=
    permutahedron_upper_feasible_set_isCompact n
  have hconvex : Convex ℝ (permutahedron_upper_feasible_set n) :=
    permutahedron_upper_feasible_set_convex n
  have hclosure :
      closure (convexHull ℝ ((permutahedron_upper_feasible_set n).extremePoints ℝ)) =
        permutahedron_upper_feasible_set n :=
    closure_convexHull_extremePoints hcompact hconvex
  have hperm_closed : IsClosed (permutahedron n) := by
    -- The permutahedron is the convex hull of a finite vertex set, hence compact and closed.
    have hperm_compact : IsCompact (permutahedron n) := by
      rw [permutahedron_eq_convexHull]
      have hvertices : (permutahedron_vertices n).Finite := by
        refine (Set.finite_range
          (fun σ : Equiv.Perm (Fin n) ↦ ascending_vector n ∘ σ)).subset ?_
        intro y hy
        obtain ⟨σ, rfl⟩ := mem_permutahedron_vertices_iff.mp hy
        exact ⟨σ, rfl⟩
      exact hvertices.isCompact_convexHull ℝ
    exact hperm_compact.isClosed
  have hextreme_subset :
      (permutahedron_upper_feasible_set n).extremePoints ℝ ⊆ permutahedron n := by
    -- Apply the extreme-point classification of the upper face.
    intro y hy
    exact extreme_point_of_upper_feasible_set_mem_permutahedron hy
  have hhull_subset :
      convexHull ℝ ((permutahedron_upper_feasible_set n).extremePoints ℝ) ⊆ permutahedron n := by
    -- Once the extreme points lie in `Π_n`, convexity of `Π_n` absorbs their convex hull.
    rw [permutahedron_eq_convexHull] at hextreme_subset ⊢
    exact convexHull_min hextreme_subset (convex_convexHull ℝ _)
  have hx_closure :
      x ∈ closure (convexHull ℝ ((permutahedron_upper_feasible_set n).extremePoints ℝ)) := by
    -- Krein-Milman reconstructs the compact convex feasible set from its extreme points.
    rw [hclosure]
    exact hx_mem
  -- Closedness extends the convex hull inclusion to its closure.
  exact closure_minimal hhull_subset hperm_closed hx_closure

/-- A point of the permutahedron `Π_n` is characterized by the subset-sum lower bound
inequalities
`∑ i ∈ S, x i ≥ \binom{|S| + 1}{2}` for every `S ⊆ Fin n`, together with the constant-sum
equation `∑ i, x i = \binom{n + 1}{2}`. The empty and full subsets are automatic from the same
formula and the total-sum constraint. -/
public theorem mem_iff_subset_sum_lower_bounds_and_total_sum
    {n : ℕ} {x : Fin n → ℝ} :
    x ∈ permutahedron n ↔
      (∀ S : Finset (Fin n), (Nat.choose (S.card + 1) 2 : ℝ) ≤ ∑ i ∈ S, x i) ∧
      ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ) := by
  constructor
  · intro hx
    refine ⟨?_, permutahedron_subset_constant_sum_hyperplane n hx⟩
    intro S
    exact permutahedron_subset_sum_inequality_valid n S hx
  · rintro ⟨hlower, htotal⟩
    -- Pass to complementary upper bounds and use the total-sum equality.
    have hupper :
        ∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤ upperRank n S := by
      intro S
      simpa [upperRank] using
        subset_sum_upper_bounds_of_lower_bounds htotal hlower S
    exact mem_permutahedron_of_subset_sum_upper_bounds_and_total_sum htotal hupper

/-- Using complements, the subset-sum description of the permutahedron is equivalently given by
the upper bounds
`∑ i ∈ S, x i ≤ \binom{n + 1}{2} - \binom{n - |S| + 1}{2}` for every `S ⊆ Fin n`, together with
the same constant-sum equation. The empty and full subsets are again automatic. -/
public theorem mem_iff_subset_sum_upper_bounds_and_total_sum
    {n : ℕ} {x : Fin n → ℝ} :
    x ∈ permutahedron n ↔
      (∀ S : Finset (Fin n),
        ∑ i ∈ S, x i ≤
          (Nat.choose (n + 1) 2 : ℝ) - (Nat.choose (n - S.card + 1) 2 : ℝ)) ∧
      ∑ i, x i = (Nat.choose (n + 1) 2 : ℝ) := by
  rw [mem_iff_subset_sum_lower_bounds_and_total_sum]
  constructor
  · rintro ⟨hlower, htotal⟩
    exact ⟨subset_sum_upper_bounds_of_lower_bounds htotal hlower, htotal⟩
  · rintro ⟨hupper, htotal⟩
    exact ⟨subset_sum_lower_bounds_of_upper_bounds htotal hupper, htotal⟩

end Permutahedron
