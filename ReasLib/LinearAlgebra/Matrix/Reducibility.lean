/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Sum

/-!
# Subset reducibility of square matrices

A finite square matrix is subset reducible when a nonempty proper subset of
indices has zero entries in its rows at every column outside the subset.
This is equivalent to block upper triangularity after ordering the complement
first and applying the same reindexing to rows and columns. Subset
irreducibility is the negation of this condition.
-/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : Type*} [Zero R]

/-- A square matrix indexed by a finite type is subset reducible if there is a nonempty proper
subset `J` of indices such that `A k j = 0` for every `k ∈ J` and `j ∉ J`. -/
def IsSubsetReducible (A : Matrix ι ι R) : Prop :=
  ∃ J : Finset ι,
    J.Nonempty ∧ J.card < Fintype.card ι ∧
      ∀ ⦃k j : ι⦄, k ∈ J → j ∉ J → A k j = 0

/-- Subset reducibility of a square matrix is classically decidable. -/
noncomputable instance instDecidableIsSubsetReducible (A : Matrix ι ι R) :
    Decidable A.IsSubsetReducible :=
  Classical.propDecidable _

/-- A square matrix is subset irreducible if it is not subset reducible. -/
def IsSubsetIrreducible (A : Matrix ι ι R) : Prop :=
  ¬ A.IsSubsetReducible

omit [DecidableEq ι] in
/-- Subset reducibility is equivalent to the existence of a nonempty proper finset of indices
whose rows vanish in every column outside that finset. -/
@[simp] theorem isSubsetReducible_iff (A : Matrix ι ι R) :
    A.IsSubsetReducible ↔
      ∃ J : Finset ι,
        J.Nonempty ∧ J.card < Fintype.card ι ∧
          ∀ ⦃k j : ι⦄, k ∈ J → j ∉ J → A k j = 0 :=
  Iff.rfl

/-- Subset reducibility is equivalent to a simultaneous row-column reindexing into a two-by-two
block upper triangular form. The complement of the witnessing subset comes first, so the zero
lower-left block consists of the entries `A k j` with `k ∈ J` and `j ∉ J`. -/
theorem isSubsetReducible_iff_exists_blockTriangularForm (A : Matrix ι ι R) :
    A.IsSubsetReducible ↔
      ∃ J : Finset ι,
        J.Nonempty ∧ J.card < Fintype.card ι ∧
          let e := (Equiv.sumCompl fun i ↦ i ∉ J).symm
          (reindex e e A).BlockTriangular (Sum.elim (fun _ ↦ (0 : Fin 2)) fun _ ↦ 1) := by
  constructor
  · rintro ⟨J, hJ_nonempty, hJ_card, hzero⟩
    refine ⟨J, hJ_nonempty, hJ_card, ?_⟩
    rw [blockTriangular_reindex_iff]
    intro i j hij
    have hi : i ∈ J := by
      by_contra hi
      simp [Function.comp_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun a : ι ↦ a ∉ J) hi] at hij
    have hj : j ∉ J := by
      intro hj
      simp [Function.comp_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun a : ι ↦ a ∉ J) (not_not_intro hi),
        Equiv.sumCompl_symm_apply_of_neg (p := fun a : ι ↦ a ∉ J) (not_not_intro hj)] at hij
    exact hzero hi hj
  · rintro ⟨J, hJ_nonempty, hJ_card, hblock⟩
    refine ⟨J, hJ_nonempty, hJ_card, ?_⟩
    rw [blockTriangular_reindex_iff] at hblock
    intro k j hk hj
    exact hblock (i := k) (j := j) (by
      simp [Function.comp_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun a : ι ↦ a ∉ J) (not_not_intro hk),
        Equiv.sumCompl_symm_apply_of_pos (p := fun a : ι ↦ a ∉ J) hj])

omit [DecidableEq ι] in
/-- Subset irreducibility is equivalent to the negation of subset reducibility. -/
@[simp] theorem isSubsetIrreducible_iff_not_isSubsetReducible (A : Matrix ι ι R) :
    A.IsSubsetIrreducible ↔ ¬ A.IsSubsetReducible :=
  Iff.rfl

end Matrix
