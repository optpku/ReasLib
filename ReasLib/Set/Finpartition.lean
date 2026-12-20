/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Partition.Finpartition

/-!
# Parts of a sequence of finite partitions

The parts of finite partitions of a sequence of sets can be indexed by pairs
consisting of a carrier index and a part of its partition. Their union is the
union of the carrier sets. If the carrier sets are pairwise disjoint, the
combined family of parts is pairwise disjoint as well.
-/

public section

open Set

namespace Finpartition

variable {Ω : Type*}

/-- The parts of finite partitions of pairwise disjoint sets are pairwise disjoint when
indexed together by their carrier index and part. -/
lemma pairwiseDisjoint_sigma_parts {u : ℕ → Set Ω}
    (hu : Pairwise fun i j ↦ Disjoint (u i) (u j)) (P : ∀ n, Finpartition (u n)) :
    Pairwise fun a b : Σ n, (P n).parts ↦ Disjoint (a.2.1 : Set Ω) (b.2.1 : Set Ω) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  by_cases hij : i = j
  · subst j
    exact (P i).disjoint a.2 b.2 fun heq ↦ hab (congrArg (Sigma.mk i) (Subtype.ext heq))
  · exact (hu hij).mono ((P i).le a.2) ((P j).le b.2)

/-- The union over all parts of a sequence of finite partitions equals the union of their
carrier sets. -/
lemma iUnion_sigma_parts {u : ℕ → Set Ω} (P : ∀ n, Finpartition (u n)) :
    (⋃ a : Σ n, (P n).parts, (a.2.1 : Set Ω)) = ⋃ n, u n := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    exact mem_iUnion.mpr ⟨a.1, (P a.1).le a.2.2 ha⟩
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    rw [← (P n).sup_parts, Finset.sup_set_eq_biUnion] at hn
    rcases mem_iUnion.mp hn with ⟨t, ht⟩
    rcases mem_iUnion.mp ht with ⟨htP, hxt⟩
    exact mem_iUnion.mpr ⟨⟨n, ⟨t, htP⟩⟩, hxt⟩

end Finpartition
