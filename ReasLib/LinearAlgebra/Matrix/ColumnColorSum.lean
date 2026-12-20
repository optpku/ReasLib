/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Row sums over column color classes

The function `Matrix.columnColorSum` sums the entries of a row over columns of
one color. Summing these class sums over all colors recovers the full row sum.
For integer class sums that differ pairwise by at most one, an integer upper
bound on their average is an upper bound on each class sum.

Auxiliary lemmas treat repeated columns. They show that repetition preserves
total unimodularity and express a color-class row sum using the number of copies
of each original column assigned that color.
-/

public section

open scoped BigOperators Matrix

variable {m n : ℕ}

namespace Matrix

/-- The sum of the entries in row `i` of `A` over the columns carrying color `c`. -/
@[expose] def columnColorSum
    {ι j C R : Type*} [Fintype j] [DecidableEq C] [AddCommMonoid R]
    (A : Matrix ι j R) (κ : j → C) (c : C) (i : ι) : R :=
  (Finset.univ.filter (fun j ↦ κ j = c)).sum (fun j ↦ A i j)

/-- Duplicating columns according to multiplicities preserves total
unimodularity after reindexing the duplicated family by `Fin`. -/
private lemma duplicatedColumns_isTotallyUnimodular
    (A : Matrix (Fin m) (Fin n) ℤ)
    (u : Fin n → ℕ)
    (hA : A.IsTotallyUnimodular) :
    ((A.submatrix id (fun a : Σ j, Fin (u j) ↦ a.1)).reindex
      (Equiv.refl _)
      (Fintype.equivFin (Σ j, Fin (u j)))).IsTotallyUnimodular := by
  -- The duplicated-column matrix is just a column submatrix, followed by a finite reindexing.
  have hDup :
      (A.submatrix id (fun a : Σ j, Fin (u j) ↦ a.1)).IsTotallyUnimodular :=
    hA.submatrix id (fun a : Σ j, Fin (u j) ↦ a.1)
  simpa using
    (_root_.Matrix.reindex_isTotallyUnimodular
      (A.submatrix id (fun a : Σ j, Fin (u j) ↦ a.1))
      (Equiv.refl _)
      (Fintype.equivFin (Σ j, Fin (u j)))).2 hDup

end Matrix

/-- If the color-class row sums differ pairwise by at most `1`, then a
single class cannot exceed the average upper bound coming from the total row sum. -/
theorem balanced_color_sums_le_rhs_of_total_bound
    {k : ℕ} (hk : 0 < k) {s : Fin k → ℤ} {B : ℤ}
    (hbalanced : ∀ c d : Fin k, c ≠ d → Int.natAbs (s c - s d) ≤ 1)
    (htotal : ∑ t : Fin k, s t ≤ k * B) :
    ∀ t : Fin k, s t ≤ B := by
  intro t
  by_contra ht
  -- If one color exceeds `B`, pairwise balance forces every other color to be at least `B`.
  have ht_succ : B + 1 ≤ s t := by
    linarith
  have hall : ∀ d : Fin k, B ≤ s d := by
    intro d
    by_cases hdt : d = t
    · simpa [hdt] using le_trans (by linarith : B ≤ B + 1) ht_succ
    · have habs : |s t - s d| ≤ 1 := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hbalanced t d (fun htd' ↦ hdt htd'.symm)
      rcases Int.abs_le_one_iff.mp habs with hdiff | hdiff | hdiff
      · linarith
      · linarith
      · linarith
  -- Splitting off the offending color yields a strict total-sum contradiction.
  have hrest :
      Finset.sum (Finset.univ.erase t) (fun _ : Fin k ↦ (B : ℤ)) ≤
        Finset.sum (Finset.univ.erase t) s := by
    exact Finset.sum_le_sum fun d hd ↦ hall d
  have hsplit : (∑ d : Fin k, s d) = s t + Finset.sum (Finset.univ.erase t) s := by
    simpa using
      (Finset.sum_erase_add (s := Finset.univ) (a := t) (f := s) (Finset.mem_univ t)).symm
  have hlarge : k * B + 1 ≤ ∑ d : Fin k, s d := by
    rw [hsplit]
    have hrest' : (((Finset.univ.erase t).card : ℕ) : ℤ) * B ≤ Finset.sum (Finset.univ.erase t) s := by
      simpa [nsmul_eq_mul] using hrest
    have hcardNat : (Finset.univ.erase t).card = k - 1 := by
      simp
    have hk1 : 1 ≤ k := hk
    have hcastsub : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - (1 : ℤ) := by
      exact Nat.cast_sub hk1
    have hrest'' : ((k : ℤ) - 1) * B ≤ Finset.sum (Finset.univ.erase t) s := by
      rw [← hcastsub]
      simpa [hcardNat] using hrest'
    linarith
  have hcontr : k * B + 1 ≤ k * B := le_trans hlarge htotal
  linarith

namespace Matrix

/-- The fiber of copies of column `j` has cardinality `u j`. -/
private lemma duplicatedColumnFiber_card
    (u : Fin n → ℕ)
    (j : Fin n) :
    (Finset.univ.filter fun a : Σ j, Fin (u j) ↦ a.1 = j).card = u j := by
  classical
  let emb : Fin (u j) ↪ Σ j, Fin (u j) :=
    ⟨fun b ↦ ⟨j, b⟩, fun a b h ↦ by cases h; rfl⟩
  have hfiber :
      Finset.univ.filter (fun a : Σ j, Fin (u j) ↦ a.1 = j) =
        Finset.univ.map emb := by
    ext a
    rcases a with ⟨j', b⟩
    constructor
    · intro ha
      have hj' : j' = j := by simpa using ha
      subst hj'
      refine Finset.mem_map.2 ?_
      exact ⟨b, by simp, rfl⟩
    · intro ha
      rcases Finset.mem_map.1 ha with ⟨x, -, hx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (congrArg Sigma.fst hx).symm⟩
  -- The fixed-`j` fiber is exactly the image of `Fin (u j)` under the obvious embedding.
  rw [hfiber, Finset.card_map, Finset.card_univ]
  simp

/-- Partitioning a fixed owner fiber by color recovers the total fiber
cardinality. -/
private lemma sum_colorFiber_card_eq_ownerFiber_card
    {α β γ : Type*}
    [Fintype α] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (owner : α → β)
    (color : α → γ)
    (b : β) :
    ∑ c : γ, ((Finset.univ.filter fun a : α ↦ owner a = b ∧ color a = c).card : ℕ) =
      (Finset.univ.filter fun a : α ↦ owner a = b).card := by
  let s : Finset α := Finset.univ.filter fun a : α ↦ owner a = b
  -- Sum the color-fiber cardinalities inside the fixed owner fiber.
  simpa [s, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using
    (Finset.sum_card_fiberwise_eq_card_filter s (Finset.univ : Finset γ) color)

/-- Partitioning the duplicated copies of one original column by color
recovers the original multiplicity. -/
private lemma sum_duplicatedColorCounts_eq_multiplicity
    {k : ℕ}
    (u : Fin n → ℕ)
    (κ : (Σ j, Fin (u j)) → Fin k)
    (j : Fin n) :
    ∑ t : Fin k,
      ((Finset.univ.filter fun a : Σ j, Fin (u j) ↦ κ a = t ∧ a.1 = j).card : ℕ) = u j := by
  -- First partition the duplicated copies of column `j` by their colors.
  calc
    ∑ t : Fin k,
        ((Finset.univ.filter fun a : Σ j, Fin (u j) ↦ κ a = t ∧ a.1 = j).card : ℕ)
      = (Finset.univ.filter fun a : Σ j, Fin (u j) ↦ a.1 = j).card := by
          simpa [and_assoc, and_left_comm, and_comm] using
            sum_colorFiber_card_eq_ownerFiber_card
              (owner := fun a : Σ j, Fin (u j) ↦ a.1)
              (color := κ)
              j
    -- Then identify that fixed-column fiber with the `u j` duplicated copies.
    _ = u j := duplicatedColumnFiber_card u j

/-- After reindexing the duplicated columns by `Fin`, the row sum over
one color class regroups into the original row coefficients weighted by the number of duplicated
copies of each original column carrying that color. -/
private lemma duplicatedColorRowSum_eq_sum_mul_fiberCounts
    {k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (u : Fin n → ℕ)
    (κFin : Fin (Fintype.card (Σ j', Fin (u j'))) → Fin k)
    (i : Fin m)
    (t : Fin k) :
    columnColorSum
        ((A.submatrix id (fun a : Σ j', Fin (u j') ↦ a.1)).reindex
          (Equiv.refl _)
          (Fintype.equivFin (Σ j', Fin (u j'))))
        κFin
        t
        i =
      ∑ j,
        A i j *
          ((Finset.univ.filter fun h : Fin (u j) ↦
              κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h⟩) = t).card : ℤ) := by
  classical
  let e : (Σ j', Fin (u j')) ≃ Fin (Fintype.card (Σ j', Fin (u j'))) :=
    Fintype.equivFin (Σ j', Fin (u j'))
  have huniv_sigma :
      (Finset.univ : Finset (Σ j', Fin (u j'))) =
        Finset.univ.sigma (fun j : Fin n ↦ (Finset.univ : Finset (Fin (u j)))) := by
    -- Every dependent pair is uniquely a column index together with one of its duplicated copies.
    ext a
    simp
  -- Reindex the filtered `Fin`-sum back to the duplicated Sigma columns.
  calc
    columnColorSum
        ((A.submatrix id (fun a : Σ j', Fin (u j') ↦ a.1)).reindex
          (Equiv.refl _)
          e)
        κFin
        t
        i =
      ∑ j : Fin (Fintype.card (Σ j', Fin (u j'))),
        if κFin j = t then
          ((A.submatrix id (fun a : Σ j', Fin (u j') ↦ a.1)).reindex
            (Equiv.refl _)
            e) i j
        else 0 := by
          unfold columnColorSum
          rw [Finset.sum_filter]
    _ =
      ∑ a : Σ j', Fin (u j'),
        if κFin (e a) = t then A i a.1 else 0 := by
          refine (Fintype.sum_equiv e.symm _ _ ?_)
          intro j
          by_cases hj : κFin j = t
          · simp [hj, Matrix.reindex_apply]
          · simp [hj, Matrix.reindex_apply]
    _ =
      (Finset.univ.filter (fun a : Σ j', Fin (u j') ↦ κFin (e a) = t)).sum
        (fun a ↦ A i a.1) := by
          rw [← Finset.sum_filter]
    _ =
      (Finset.univ.sigma fun j : Fin n ↦
        (Finset.univ.filter fun h : Fin (u j) ↦ κFin (e ⟨j, h⟩) = t)).sum
        (fun a ↦ A i a.1) := by
          -- Split the Sigma-indexed filter fiberwise by the original column owner.
          rw [huniv_sigma]
          congr
          ext a
          rcases a with ⟨j, h⟩
          simp [Finset.filter_sigma']
    _ = ∑ j,
          (Finset.univ.filter fun h : Fin (u j) ↦ κFin (e ⟨j, h⟩) = t).sum
            (fun _ ↦ A i j) := by
          rw [Finset.sum_sigma']
    _ = ∑ j,
          A i j *
            ((Finset.univ.filter fun h : Fin (u j) ↦ κFin (e ⟨j, h⟩) = t).card : ℤ) := by
          -- Each inner sum is constant, so it collapses to a cardinality factor.
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ =
      ∑ j,
        A i j *
          ((Finset.univ.filter fun h : Fin (u j) ↦
              κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h⟩) = t).card : ℤ) := by
          simp [e]

/-- Counting duplicated copies of a fixed original column by color can
be written either on the `Fin (u j)` fiber or on the full Sigma index with an owner filter. -/
private lemma duplicatedColorCount_eq_sigmaFilterCard
    {k : ℕ}
    (u : Fin n → ℕ)
    (κFin : Fin (Fintype.card (Σ j', Fin (u j'))) → Fin k)
    (j : Fin n)
    (t : Fin k) :
    ((Finset.univ.filter fun h : Fin (u j) ↦
        κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h⟩) = t).card : ℤ) =
      ((Finset.univ.filter fun a : Σ j', Fin (u j') ↦
          κFin (Fintype.equivFin (Σ j', Fin (u j')) a) = t ∧ a.1 = j).card : ℤ) := by
  classical
  let emb : Fin (u j) ↪ Σ j', Fin (u j') :=
    ⟨fun h ↦ ⟨j, h⟩, fun a b hab ↦ by cases hab; rfl⟩
  have hfilter :
      Finset.univ.filter (fun a : Σ j', Fin (u j') ↦
          κFin (Fintype.equivFin (Σ j', Fin (u j')) a) = t ∧ a.1 = j) =
        (Finset.univ.filter fun h : Fin (u j) ↦
          κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h⟩) = t).map emb := by
    -- Both finite sets enumerate exactly the duplicated copies of column `j` colored by `t`.
    ext a
    rcases a with ⟨j', h⟩
    constructor
    · intro ha
      have hmem := Finset.mem_filter.1 ha
      have hj' : j' = j := by simpa using hmem.2.2
      subst hj'
      refine Finset.mem_map.2 ?_
      exact ⟨h, by simpa using hmem.2.1, rfl⟩
    · intro ha
      rcases Finset.mem_map.1 ha with ⟨h', hh', hEq⟩
      have hcolor : κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h'⟩) = t :=
        (Finset.mem_filter.1 hh').2
      cases hEq
      exact Finset.mem_filter.2 ⟨by simp, by simp [hcolor]⟩
  -- Replace the Sigma-owner filter by the corresponding fiberwise filtered image.
  rw [hfilter, Finset.card_map]

/-- The duplicated-column row sum for one color is exactly the original
row dotted with the Sigma-indexed color-count vector used in the final IDP assembly. -/
private lemma duplicatedColorRowSum_eq_sum_mul_sigmaCounts
    {k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (u : Fin n → ℕ)
    (κFin : Fin (Fintype.card (Σ j', Fin (u j'))) → Fin k)
    (i : Fin m)
    (t : Fin k) :
    columnColorSum
        ((A.submatrix id (fun a : Σ j', Fin (u j') ↦ a.1)).reindex
          (Equiv.refl _)
          (Fintype.equivFin (Σ j', Fin (u j'))))
        κFin
        t
        i =
      ∑ j,
        A i j *
          ((Finset.univ.filter fun a : Σ j', Fin (u j') ↦
              κFin (Fintype.equivFin (Σ j', Fin (u j')) a) = t ∧ a.1 = j).card : ℤ) := by
  -- Rewrite the per-column counts as counts in the dependent sum.
  calc
    columnColorSum
        ((A.submatrix id (fun a : Σ j', Fin (u j') ↦ a.1)).reindex
          (Equiv.refl _)
          (Fintype.equivFin (Σ j', Fin (u j'))))
        κFin
        t
        i =
      ∑ j,
        A i j *
          ((Finset.univ.filter fun h : Fin (u j) ↦
              κFin (Fintype.equivFin (Σ j', Fin (u j')) ⟨j, h⟩) = t).card : ℤ) := by
          simpa using
            duplicatedColorRowSum_eq_sum_mul_fiberCounts A u κFin i t
    _ = ∑ j,
          A i j *
            ((Finset.univ.filter fun a : Σ j', Fin (u j') ↦
                κFin (Fintype.equivFin (Σ j', Fin (u j')) a) = t ∧ a.1 = j).card : ℤ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [duplicatedColorCount_eq_sigmaFilterCard u κFin j t]

/-- Summing the color-sliced row sums over all colors recovers the full
row sum. -/
theorem sum_columnColorSum_eq_rowSum
    {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (κ : Fin n → Fin k) (i : Fin m) :
    (∑ c : Fin k, columnColorSum A κ c i) = ∑ j : Fin n, A i j := by
  -- Rewrite the filtered color sums as indicator sums and let each column contribute once.
  unfold columnColorSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp

end Matrix
