/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic

/-!
# Nonredundancy of maximal clique inequalities

For a finite maximal clique `K` with at least two vertices, its clique inequality
is independent of the inequalities for all other finite cliques, even with
vertex weights constrained to the unit interval. Assigning weight
`1 / (|K| - 1)` to each vertex of `K` and zero elsewhere violates the
inequality for `K`. Every other clique meets `K` in at most `|K| - 1` vertices,
so its weight is at most one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 2.4.2.
-/

public section

open scoped BigOperators

universe u

namespace SimpleGraph

private lemma castPred_pos (n : ℕ) (hn : 1 < n) : (0 : ℝ) < (n - 1 : ℕ) := by
  exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)

private lemma oneDivCastPred_mem_Icc (n : ℕ) (hn : 1 < n) :
    1 / ((n - 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpredPosNat : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hpredPos : (0 : ℝ) < (n - 1 : ℕ) := castPred_pos n hn
  constructor
  · exact (one_div_pos.mpr hpredPos).le
  · rw [div_le_one hpredPos]
    exact_mod_cast hpredPosNat

private lemma oneLtCastDivCastPred (n : ℕ) (hn : 1 < n) :
    (1 : ℝ) < n / ((n - 1 : ℕ) : ℝ) := by
  have hpredPos : (0 : ℝ) < (n - 1 : ℕ) := castPred_pos n hn
  rw [one_lt_div hpredPos]
  exact_mod_cast Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos

private lemma ite_mem_Icc_zero_one (p : Prop) [Decidable p] {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : (if p then c else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p
  · simpa only [hp, ite_eq_left] using hc
  · simp only [hp, ite_false, Set.mem_Icc, le_refl, zero_le_one, and_self]

open scoped Classical in
private lemma sumIteMem_eq_card_nsmul {α M : Type*} [AddCommMonoid M]
    (s t : Finset α) (c : M) :
    s.sum (fun a ↦ if a ∈ t then c else 0) = (s ∩ t).card • c := by
  simp only [Finset.sum_ite_mem, Finset.sum_const]

open scoped Classical in
private lemma notSubsetOfNeMaximalClique {V : Type u} {G : SimpleGraph V}
    {K L : Finset V} (hK : Maximal G.IsClique K) (hL : G.IsClique L)
    (hne : L ≠ K) : ¬ K ⊆ L := by
  intro hKL
  exact hne (Finset.coe_injective (hK.eq_of_le hL hKL).symm)

open scoped Classical in
private lemma interCard_le_pred_of_maximalClique {V : Type u} {G : SimpleGraph V}
    {K L : Finset V} (hK : Maximal G.IsClique K) (hL : G.IsClique L)
    (hne : L ≠ K) : (L ∩ K).card ≤ K.card - 1 := by
  classical
  have hinterNe : L ∩ K ≠ K := by
    intro hinterEq
    have hKL : K ⊆ L := by
      rw [← hinterEq]
      exact Finset.inter_subset_left
    exact notSubsetOfNeMaximalClique hK hL hne hKL
  have hinterStrict : L ∩ K ⊂ K :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hinterNe⟩
  exact Nat.le_sub_one_of_lt (Finset.card_lt_card hinterStrict)

open scoped Classical in
private lemma cliqueSupportWeightSum_le_one {V : Type u} {G : SimpleGraph V}
    {K L : Finset V} (hK : Maximal G.IsClique K) (hKcard : 1 < K.card)
    (hne : L ≠ K) (hL : G.IsClique L) :
    L.sum (fun v ↦ if v ∈ K then 1 / ((K.card - 1 : ℕ) : ℝ) else 0) ≤ 1 := by
  classical
  have hdenPos : (0 : ℝ) < (K.card - 1 : ℕ) := castPred_pos K.card hKcard
  have hinterCard : ((L ∩ K).card : ℝ) ≤ (K.card - 1 : ℕ) :=
    Nat.cast_le.mpr (interCard_le_pred_of_maximalClique hK hL hne)
  rw [sumIteMem_eq_card_nsmul, nsmul_eq_mul, ← div_eq_mul_one_div,
    div_le_one hdenPos]
  exact hinterCard

open scoped Classical in
private lemma cliqueSupportWeightSum_gt_one {V : Type u} {K : Finset V} (hKcard : 1 < K.card) :
    1 < K.sum (fun v ↦ if v ∈ K then 1 / ((K.card - 1 : ℕ) : ℝ) else 0) := by
  rw [sumIteMem_eq_card_nsmul, Finset.inter_self, nsmul_eq_mul,
    ← div_eq_mul_one_div]
  exact oneLtCastDivCastPred K.card hKcard

/-- A maximal clique inequality is nonredundant: an explicit real weighting satisfies all distinct
clique inequalities and violates the inequality for the given maximal clique. -/
theorem maximalCliqueNonredundancy {V : Type u} (G : SimpleGraph V) {K : Finset V}
    (hK : Maximal G.IsClique K) (hKcard : 1 < K.card) :
    ∃ x : V → ℝ,
      (∀ v, x v ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ K' : Finset V, K' ≠ K → G.IsClique K' → K'.sum x ≤ 1) ∧
      1 < K.sum x := by
  classical
  use fun v ↦ if v ∈ K then 1 / ((K.card - 1 : ℕ) : ℝ) else 0
  constructor
  · intro v
    exact ite_mem_Icc_zero_one (v ∈ K) (oneDivCastPred_mem_Icc K.card hKcard)
  constructor
  · intro K' hne hK'
    exact cliqueSupportWeightSum_le_one hK hKcard hne hK'
  · exact cliqueSupportWeightSum_gt_one hKcard

end SimpleGraph
