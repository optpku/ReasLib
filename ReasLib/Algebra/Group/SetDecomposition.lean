/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Unique decompositions in pointwise sums of sets

For nonempty subsets `C` and `D` of an additive commutative group, every element
of `C + D` has a unique expression as a sum of one element from each set if and
only if `(C - C) ∩ (D - D) = {0}`. The criterion follows by rearranging an
equality between two sums as an equality between a difference from each set.
-/

public section

open scoped Pointwise

namespace Set
section
variable {E : Type*} [AddCommGroup E]

/-- Unique decomposition forces elements of `(C - C) ∩ (D - D)` to be zero. -/
private lemma unique_decomp_imp_intersection_subset_zero {C D : Set E}
    (huniq : ∀ x ∈ C + D, ∃! yz : E × E,
      yz.1 ∈ C ∧ yz.2 ∈ D ∧ x = yz.1 + yz.2) :
    ∀ v, v ∈ (C - C) ∩ (D - D) → v = 0 := by
  intro v hv
  rcases hv with ⟨hvC, hvD⟩
  rcases (Set.mem_sub).1 hvC with ⟨c1, hc1, c2, hc2, rfl⟩
  rcases (Set.mem_sub).1 hvD with ⟨d1, hd1, d2, hd2, h_eq⟩
  have hx : c2 + d1 = c1 + d2 := by
    have hx' : d1 + c2 = c1 + d2 :=
      (sub_eq_sub_iff_add_eq_add).1 h_eq
    simpa [add_comm] using hx'
  have hx_mem : c2 + d1 ∈ C + D :=
    (Set.mem_add).2 ⟨c2, hc2, d1, hd1, rfl⟩
  rcases huniq (c2 + d1) hx_mem with ⟨yz, hyz, hyz_unique⟩
  have hcd : (c2, d1) = yz := by
    apply hyz_unique
    exact ⟨hc2, hd1, rfl⟩
  have hcd' : (c1, d2) = yz := by
    apply hyz_unique
    exact ⟨hc1, hd2, hx⟩
  have hpair : (c2, d1) = (c1, d2) := by
    calc
      (c2, d1) = yz := hcd
      _ = (c1, d2) := hcd'.symm
  have hc_eq : c1 = c2 := by
    exact (congrArg Prod.fst hpair).symm
  simp [hc_eq]

/-- If `C` and `D` are nonempty, then `0 ∈ (C - C) ∩ (D - D)`. -/
private lemma zero_mem_intersection_of_nonempty {C D : Set E}
    (hC : C.Nonempty) (hD : D.Nonempty) :
    (0 : E) ∈ (C - C) ∩ (D - D) := by
  rcases hC with ⟨c, hc⟩
  rcases hD with ⟨d, hd⟩
  refine ⟨?_, ?_⟩
  · exact (Set.mem_sub).2 ⟨c, hc, c, hc, by simp⟩
  · exact (Set.mem_sub).2 ⟨d, hd, d, hd, by simp⟩

/-- Intersection criterion implies uniqueness of decompositions in `C + D`. -/
private lemma intersection_eq_zero_imp_unique_decomp {C D : Set E}
    (hinter : (C - C) ∩ (D - D) = ({0} : Set E)) :
    ∀ x ∈ C + D, ∃! yz : E × E,
      yz.1 ∈ C ∧ yz.2 ∈ D ∧ x = yz.1 + yz.2 := by
  intro x hx
  rcases (Set.mem_add).1 hx with ⟨y, hy, z, hz, rfl⟩
  refine ⟨(y, z), ⟨hy, hz, rfl⟩, ?_⟩
  intro yz hyz
  rcases hyz with ⟨hyz1, hyz2, hyz_eq⟩
  have hsub : y - yz.1 = yz.2 - z := by
    apply (sub_eq_sub_iff_add_eq_add).2
    simpa [add_comm] using hyz_eq
  have hyC : y - yz.1 ∈ C - C :=
    (Set.mem_sub).2 ⟨y, hy, yz.1, hyz1, rfl⟩
  have hyD : y - yz.1 ∈ D - D := by
    have : yz.2 - z ∈ D - D :=
      (Set.mem_sub).2 ⟨yz.2, hyz2, z, hz, rfl⟩
    simpa [hsub] using this
  have hmem : y - yz.1 ∈ (C - C) ∩ (D - D) := ⟨hyC, hyD⟩
  have hzero : y - yz.1 = 0 := by
    have : y - yz.1 ∈ ({0} : Set E) := by
      simpa [hinter] using hmem
    simpa using this
  have hy_eq : y = yz.1 := sub_eq_zero.mp hzero
  have hz_eq : yz.2 = z := by
    have hz0 : yz.2 - z = 0 := by
      simpa [hzero] using hsub.symm
    exact sub_eq_zero.mp hz0
  ext <;> simp [hy_eq.symm, hz_eq]

/-- For two nonempty subsets of an additive commutative group, every point of their sum has a unique decomposition into a pair from the two sets if and only if the intersection of their self-difference sets is `{0}`. -/
theorem unique_add_decomposition_iff_inter_sub_self
    (C D : Set E) (hC : C.Nonempty) (hD : D.Nonempty) :
    (∀ x ∈ C + D, ∃! yz : E × E,
      yz.1 ∈ C ∧ yz.2 ∈ D ∧ x = yz.1 + yz.2) ↔
      (C - C) ∩ (D - D) = ({0} : Set E) := by
  constructor
  · intro huniq
    ext v
    constructor
    · intro hv
      have hv0 :=
        unique_decomp_imp_intersection_subset_zero (C := C) (D := D) huniq v hv
      simp [Set.mem_singleton_iff, hv0]
    · intro hv
      have hv0 : v = 0 := by
        simpa [Set.mem_singleton_iff] using hv
      have h0mem :
          (0 : E) ∈ (C - C) ∩ (D - D) :=
        zero_mem_intersection_of_nonempty (C := C) (D := D) hC hD
      simpa [hv0] using h0mem
  · intro hinter
    exact intersection_eq_zero_imp_unique_decomp (C := C) (D := D) hinter

end
end Set
