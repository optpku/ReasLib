/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Radon

/-!
# Radon's theorem

A set with at least `finrank 𝕜 E + 2` points in a finite-dimensional
ordered vector space can be partitioned into two disjoint subsets
whose convex hulls intersect. The theorem applies to infinite sets
as well. The proof partitions an affinely dependent finite subset
and then assigns the remaining points to one part.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.14.
-/

@[expose] public section

open Module
open Set

namespace ReasLib.Analysis.Convex

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]

private lemma not_affineIndependent_subtype_val_of_encard_eq [FiniteDimensional 𝕜 E]
    (T : Set E) (hT : T.encard = finrank 𝕜 E + 2) :
    ¬ AffineIndependent 𝕜 (Subtype.val : T → E) := by
  classical
  -- Local instance justification (proof-local temporary data): finite subtype data is needed only for this cardinality conversion.
  letI : Fintype T := Set.Finite.fintype <| Set.finite_of_encard_eq_coe hT
  have hcard_enat : (Fintype.card T : ℕ∞) = finrank 𝕜 E + 2 := by
    rw [Set.coe_fintypeCard]
    exact hT
  have hcard : Fintype.card T = finrank 𝕜 E + 2 := ENat.natCast_inj.mp hcard_enat
  rw [← finrank_vectorSpan_le_iff_not_affineIndependent 𝕜 (Subtype.val : T → E) hcard]
  exact Submodule.finrank_le _

variable [LinearOrder 𝕜]

private lemma subtype_val_image_union_compl_eq {α : Type*} (T : Set α) (I : Set T) :
    (Subtype.val '' I) ∪ (Subtype.val '' Iᶜ) = T := by
  rw [Set.image_union_image_compl_eq_range (Subtype.val : T → α),
    Subtype.range_coe_subtype, ofPred_mem_eq]

private lemma exists_partition_of_subset_image_partition
    {S T : Set E} (hTS : T ⊆ S) (I : Set T)
    (hI : (convexHull 𝕜 (Subtype.val '' I) ∩ convexHull 𝕜 (Subtype.val '' Iᶜ)).Nonempty) :
    ∃ left right : Set E,
      Disjoint left right ∧
        left ∪ right = S ∧
          (convexHull 𝕜 left ∩ convexHull 𝕜 right).Nonempty := by
  classical
  have h_left_subset : (Subtype.val '' I) ⊆ T := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    exact y.property
  have h_image_disjoint : Disjoint (Subtype.val '' I) (Subtype.val '' Iᶜ) := by
    refine Set.disjoint_left.2 ?_
    intro x hxI hxIc
    rcases hxI with ⟨y, hy, rfl⟩
    rcases hxIc with ⟨z, hz, hzval⟩
    have hyz : z = y := Subtype.ext hzval
    exact hz <| hyz ▸ hy
  have h_left_disjoint_diff : Disjoint (Subtype.val '' I) (S \ T) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hxST
    exact hxST.2 <| h_left_subset hx
  refine ⟨Subtype.val '' I, (Subtype.val '' Iᶜ) ∪ (S \ T), ?_, ?_, ?_⟩
  · exact Set.disjoint_union_right.2 ⟨h_image_disjoint, h_left_disjoint_diff⟩
  · calc
      (Subtype.val '' I) ∪ ((Subtype.val '' Iᶜ) ∪ (S \ T))
          = ((Subtype.val '' I) ∪ (Subtype.val '' Iᶜ)) ∪ (S \ T) := by
              rw [union_assoc]
      _ = T ∪ (S \ T) := by rw [subtype_val_image_union_compl_eq]
      _ = S := by simpa [union_comm] using union_sdiff_cancel hTS
  · refine hI.mono ?_
    intro x hx
    exact ⟨hx.1, convexHull_mono (subset_union_left : (Subtype.val '' Iᶜ) ⊆
      (Subtype.val '' Iᶜ) ∪ (S \ T)) hx.2⟩

variable [IsStrictOrderedRing 𝕜]

/-- If a subset of a finite-dimensional ordered vector space has at least `finrank 𝕜 E + 2`
points, it admits a partition into disjoint parts whose convex hulls intersect. -/
theorem radon_theorem [FiniteDimensional 𝕜 E] (S : Set E)
    (h_card : (finrank 𝕜 E + 2 : ℕ∞) ≤ S.encard) :
    ∃ S₁ S₂ : Set E,
      Disjoint S₁ S₂ ∧
        S₁ ∪ S₂ = S ∧
          (convexHull 𝕜 S₁ ∩ convexHull 𝕜 S₂).Nonempty := by
  classical
  obtain ⟨T, hTS, hT⟩ := exists_subset_encard_eq h_card
  have h_dep : ¬ AffineIndependent 𝕜 (Subtype.val : T → E) :=
    not_affineIndependent_subtype_val_of_encard_eq T hT
  obtain ⟨I, hI⟩ := Convex.radon_partition h_dep
  exact exists_partition_of_subset_image_partition hTS I hI

end ReasLib.Analysis.Convex
