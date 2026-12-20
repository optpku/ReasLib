/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Order.Antichain
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimal and weighted exponents

In a finite product of well-founded real exponent sets, every exponent of a subset
lies above one of its finitely many coordinatewise minimal exponents. Nonnegative
weights give a well-founded set of weighted sums. For strictly positive weights,
only finitely many natural-number multiindices have weighted sum below a fixed bound.
-/

public section

open scoped BigOperators

namespace Real

/-- A subset of a finite product of well-founded coordinate supports has finitely many
coordinatewise minimal exponents, and each of its exponents lies above a minimal one. -/
lemma finite_minimal_monomial_exponents {ι : Type*} [Finite ι]
    {powers : Set (ι → ℝ)} {support : ι → Set ℝ}
    (hSupport : ∀ i, (support i).IsWF) (hPowers : powers ⊆ Set.univ.pi support) :
    {a | Minimal (· ∈ powers) a}.Finite ∧
      ∀ a ∈ powers, ∃ b ≤ a, Minimal (· ∈ powers) b := by
  -- Dickson's lemma gives a partially well-ordered product of coordinate supports.
  have hPWO : powers.IsPWO := (Set.IsPWO.pi fun i ↦ (hSupport i).isPWO).mono hPowers
  -- Minimal exponents form an antichain; every exponent dominates a minimal one.
  exact ⟨(setOfPred_minimal_antichain (· ∈ powers)).finite_of_partiallyWellOrderedOn
      (hPWO.mono fun _ ha ↦ ha.1), fun _ ha ↦ hPWO.exists_le_minimal ha⟩

/-- A weighted sum of finitely many coordinates with
well-founded exponent supports has well-founded range for nonnegative weights. -/
lemma isWF_range_weighted_sum {ι index : Type*} [Fintype ι] (support : ι → Set ℝ)
    (hSupport : ∀ i, (support i).IsWF) (powers : index → ι → ℝ)
    (hMem : ∀ n i, powers n i ∈ support i) (weight : ι → ℝ) (hWeight : ∀ i, 0 ≤ weight i) :
    (Set.range fun n ↦ ∑ i, weight i * powers n i).IsWF := by
  -- The finite product of coordinate supports is partially well ordered.
  have hProd := Set.IsPWO.pi fun i ↦ (hSupport i).isPWO
  have hMono : Monotone (fun p : ι → ℝ ↦ ∑ i, weight i * p i) :=
    fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hWeight i)
  -- The weight map is monotone; its image contains all realized weights.
  refine (hProd.image_of_monotone hMono).isWF.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨powers n, Set.mem_pi.mpr fun i _ ↦ hMem n i, rfl⟩

/-- For positive weights, the multiindices of bounded weight
are contained in a finite box. -/
lemma finite_weighted_multiindices_le {ι : Type*} [Fintype ι] (weight : ι → ℝ)
    (positive : ∀ i, 0 < weight i) (bound : ℝ) :
    {powers : ι → ℕ | (∑ i, weight i * powers i) ≤ bound}.Finite := by
  classical
  -- Each summand is nonnegative, so the same bound controls every coordinate.
  obtain ⟨limit, beyond⟩ := exists_nat_gt bound
  choose sides hsides using fun i ↦ exists_nat_gt ((limit : ℝ) / weight i)
  have inBox (powers : {powers : ι → ℕ | (∑ i, weight i * powers i) ≤ bound}) (i : ι) :
      powers.val i < sides i := by
    have single : weight i * (powers.val i : ℝ) ≤ ∑ j, weight j * powers.val j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (positive j).le (Nat.cast_nonneg _))
        (Finset.mem_univ i)
    have coordinate : (powers.val i : ℝ) < (limit : ℝ) / weight i :=
      (lt_div_iff₀ (positive i)).mpr (by simpa only [mul_comm] using
        (single.trans powers.property).trans_lt beyond)
    exact_mod_cast coordinate.trans (hsides i)
  -- The box is a finite product of finite ordinal types.
  refine Set.finite_coe_iff.mp (Finite.of_injective (fun powers i ↦ ⟨powers.val i, inBox powers i⟩ :
    {powers : ι → ℕ | (∑ i, weight i * powers i) ≤ bound} → ((i : ι) → Fin (sides i))) ?_)
  intro left right equal
  exact Subtype.ext (funext fun i ↦ congrArg (fun x ↦ (x i).val) equal)

end Real
