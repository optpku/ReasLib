/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linear dependence and maximal independent subsets

A dependent finite family over the reals has a vanishing linear combination with
at least one strictly positive coefficient. The result is stated both for a family
restricted to a finite set and for a family indexed by `Fin`.

Over a division ring, an inclusionwise maximal linearly independent subset of a set
spans the same submodule as the full set.
-/

@[expose] public section

/-- A dependent finite family in a real module admits a vanishing linear combination
with a strictly positive coefficient at an index in the given finite support. -/
theorem exists_sum_smul_eq_zero_pos_of_not_linearIndepOn
    {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (v : ι → E) (s : Finset ι)
    (hs_dep : ¬ LinearIndepOn ℝ v (s : Set ι)) :
    ∃ d : ι → ℝ, s.sum (fun i ↦ d i • v i) = 0 ∧ ∃ i ∈ s, 0 < d i := by
  rcases (not_linearIndepOn_finset_iff).mp hs_dep with ⟨d, hd_sum, i, hi, hdi_ne⟩
  by_cases hdi_pos : 0 < d i
  · -- The initial dependence already points in a positive direction.
    exact ⟨d, hd_sum, i, hi, hdi_pos⟩
  · -- Otherwise negate the relation so that the chosen nonzero coefficient becomes positive.
    refine ⟨fun j ↦ -d j, ?_, i, hi, ?_⟩
    · simpa [neg_smul] using congrArg Neg.neg hd_sum
    · have hdi_neg : d i < 0 := lt_of_le_of_ne (le_of_not_gt hdi_pos) hdi_ne
      simpa using neg_pos.mpr hdi_neg

/-- A linear dependence yields a relation with a positive coefficient. -/
lemma exists_linear_relation_sum_smul_eq_zero_exists_pos {m : Nat}
    {V : Type*} [AddCommGroup V] [Module Real V]
    (s : Fin m → V) (hlin : ¬ LinearIndependent Real s) :
    ∃ μ : Fin m → Real, (∑ i, μ i • s i = 0) ∧ (∃ i, 0 < μ i) := by
  have hdep : ¬ LinearIndepOn ℝ s (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    simpa only [Finset.coe_univ, linearIndepOn_univ_iff] using hlin
  simpa using exists_sum_smul_eq_zero_pos_of_not_linearIndepOn s Finset.univ hdep

universe u

/-- An inclusionwise maximal linearly independent subset `S'` of `S` spans the
same submodule as `S`. Maximality says that inserting any element of `S \ S'`
destroys linear independence. -/
theorem LinearIndepOn.span_eq_of_maximal_subset
    {K : Type u} [DivisionRing K] {V : Type*} [AddCommGroup V] [Module K V] {S S' : Set V}
    (hsubset : S' ⊆ S)
    (hindep : LinearIndepOn K id S')
    (hmax : ∀ ⦃x : V⦄, x ∈ S → x ∉ S' → ¬ LinearIndepOn K id (insert x S')) :
    Submodule.span K S = Submodule.span K S' := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    intro x hx
    by_cases hx' : x ∈ S'
    · exact Submodule.subset_span hx'
    · by_contra hxspan
      have hinsert : LinearIndepOn K id (insert x S') :=
        (LinearIndepOn.notMem_span_iff_id hindep).1 hxspan |>.1
      exact hmax hx hx' hinsert
  · exact Submodule.span_mono hsubset
