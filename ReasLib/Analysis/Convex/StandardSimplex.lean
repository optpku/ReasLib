/-
Copyright (c) 2019 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bentkamp, Yury Kudryashov, Yaël Dillies, Joël Riou
Source: https://github.com/leanprover-community/mathlib4
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Convex.StdSimplex

/-! The standard simplex as a subset of the space of coordinate functions. -/

@[expose] public section

open Set Convex
open scoped BigOperators

section OrderedSemiring

variable (𝕜) (ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι]

/-- The standard simplex in the space of functions `ι → 𝕜` consists of the nonnegative
coordinate vectors whose sum is `1`. -/
def standardSimplex : Set (ι → 𝕜) :=
  { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }

theorem standardSimplex_eq_inter : standardSimplex 𝕜 ι = (⋂ x, { f | 0 ≤ f x }) ∩ { f | ∑ x, f x = 1 } := by
  ext f
  simp only [standardSimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- For finite index types, the coordinate simplex is exactly the image of the
weights of Mathlib's finitely supported simplex. -/
theorem standardSimplex_eq_range_weights :
    standardSimplex 𝕜 ι =
      Set.range (fun w : Convexity.StdSimplex 𝕜 ι ↦ (w.weights : ι → 𝕜)) := by
  rw [standardSimplex_eq_inter, Convexity.StdSimplex.range_toFun_comp_weights]

theorem convex_standardSimplex [IsOrderedRing 𝕜] : Convex 𝕜 (standardSimplex 𝕜 ι) := by
  refine fun f hf g hg a b ha hb hab => ⟨fun x => ?_, ?_⟩
  · apply_rules [add_nonneg, mul_nonneg, hf.1, hg.1]
  · simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, hf.2, hg.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]

/-- The standard simplex in the zero-dimensional space is empty. -/
lemma standardSimplex_of_isEmpty_index [IsEmpty ι] [Nontrivial 𝕜] : standardSimplex 𝕜 ι = ∅ :=
  eq_empty_of_forall_notMem <| by rintro f ⟨-, hf⟩; simp at hf

variable {ι}

variable {𝕜} in
/-- All values of a function `f ∈ standardSimplex 𝕜 ι` belong to `[0, 1]`. -/
theorem mem_Icc_of_mem_standardSimplex [IsOrderedAddMonoid 𝕜]
    {f : ι → 𝕜} (hf : f ∈ standardSimplex 𝕜 ι) (x) :
    f x ∈ Icc (0 : 𝕜) 1 :=
  ⟨hf.1 x, hf.2 ▸ Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)⟩

/-- `standardSimplex 𝕜 ι` is a subset of the unit cube -/
theorem standardSimplex_subset_Icc [IsOrderedAddMonoid 𝕜] : standardSimplex 𝕜 ι ⊆ Icc 0 1 := by
  intro f h
  rw [← pi_univ_Icc, univ_pi_eq_iInter, mem_iInter]
  simpa using fun i ↦ mem_Icc_of_mem_standardSimplex h i

variable [DecidableEq ι] [ZeroLEOneClass 𝕜]

theorem single_mem_standardSimplex (i : ι) : Pi.single i 1 ∈ standardSimplex 𝕜 ι :=
  ⟨le_update_iff.2 ⟨zero_le_one, fun _ _ ↦ le_rfl⟩, by simp⟩

theorem ite_eq_mem_standardSimplex (i : ι) : (if i = · then (1 : 𝕜) else 0) ∈ standardSimplex 𝕜 ι := by
  simpa only [@eq_comm _ i, ← Pi.single_apply] using single_mem_standardSimplex 𝕜 i


end OrderedSemiring

section Field

variable (R : Type*) (ι : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]

/-- `standardSimplex 𝕜 ι` is the convex hull of the canonical basis in `ι → 𝕜`. -/
theorem convexHull_basis_eq_standardSimplex [DecidableEq ι] :
    convexHull R (range fun i j : ι => if i = j then (1 : R) else 0) = standardSimplex R ι := by
  refine Subset.antisymm (convexHull_min ?_ (convex_standardSimplex R ι)) ?_
  · rintro _ ⟨i, rfl⟩
    exact ite_eq_mem_standardSimplex R i
  · rintro w ⟨hw₀, hw₁⟩
    rw [pi_eq_sum_univ w]
    rw [← Finset.univ.centerMass_eq_of_sum_1 _ hw₁]
    exact Finset.univ.centerMass_mem_convexHull (fun i _ => hw₀ i) (hw₁.symm ▸ zero_lt_one)
      fun i _ => mem_range_self i

/-- `standardSimplex 𝕜 ι` is the convex hull of the points `Pi.single i 1` for `i : ι`. -/
theorem convexHull_range_single_eq_standardSimplex [DecidableEq ι] :
    convexHull R (range fun i : ι ↦ Pi.single i 1) = standardSimplex R ι := by
  convert! convexHull_basis_eq_standardSimplex R ι
  aesop

end Field

section GeneralTopology
variable (𝕜 ι : Type*) [Fintype ι]
  [TopologicalSpace 𝕜] [Semiring 𝕜] [PartialOrder 𝕜] [OrderClosedTopology 𝕜] [ContinuousAdd 𝕜]

/-- `standardSimplex 𝕜 ι` is closed. -/
theorem isClosed_standardSimplex : IsClosed (standardSimplex 𝕜 ι) := by
  rw [standardSimplex_eq_inter]
  apply IsClosed.inter
  · apply isClosed_iInter
    exact fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (by fun_prop) continuous_const

/-- `standardSimplex 𝕜 ι` is compact. -/
theorem isCompact_standardSimplex [CompactIccSpace 𝕜] [IsOrderedAddMonoid 𝕜] :
    IsCompact (standardSimplex 𝕜 ι) :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_standardSimplex 𝕜 ι) (standardSimplex_subset_Icc 𝕜)

instance standardSimplex.instCompactSpace_coe [CompactIccSpace 𝕜] [IsOrderedAddMonoid 𝕜] :
    CompactSpace (standardSimplex 𝕜 ι) :=
  isCompact_iff_compactSpace.mp <| isCompact_standardSimplex 𝕜 _

end GeneralTopology

namespace standardSimplex

variable {S : Type*} [Semiring S] [PartialOrder S] {X : Type*} [Fintype X]

@[macro_inline]
instance : FunLike (standardSimplex S X) X S where
  coe s := s.val
  coe_injective := by aesop

@[ext high]
lemma ext {s t : standardSimplex S X} (h : (s : X → S) = t) : s = t := by
  ext : 1
  assumption

@[simp] lemma zero_le (s : standardSimplex S X) (x : X) : 0 ≤ s x := s.2.1 x

@[simp] lemma sum_eq_one (s : standardSimplex S X) : ∑ x, s x = 1 := s.2.2

variable [IsOrderedRing S] in
@[simp] lemma le_one (s : standardSimplex S X) (x : X) : s x ≤ 1 := by
  rw [← sum_eq_one s]
  exact Finset.single_le_sum (by simp) (by simp)


variable [ZeroLEOneClass S]

/-- The vertex corresponding to `x : X` in `standardSimplex S X`. -/
abbrev vertex [DecidableEq X] (x : X) : standardSimplex S X :=
  ⟨Pi.single x 1, single_mem_standardSimplex S x⟩

@[simp] lemma vertex_coe [DecidableEq X] (x : X) :
    ⇑(vertex (S := S) x) = Pi.single x 1 := rfl

lemma vertex_injective [Nontrivial S] [DecidableEq X] :
    Function.Injective (vertex (S := S) (X := X)) := by
  intro x y h
  replace h := congr($h x)
  by_contra!
  simp [Pi.single_eq_of_ne this] at h

instance [Nonempty X] : Nonempty (standardSimplex S X) := by
  classical
  exact ⟨vertex (Classical.arbitrary _)⟩

instance [Nontrivial S] [Nontrivial X] : Nontrivial (standardSimplex S X) where
  exists_pair_ne := by
    classical
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    exact ⟨vertex x, vertex y, fun h ↦ hxy (vertex_injective h)⟩

instance [Subsingleton X] : Subsingleton (standardSimplex S X) where
  allEq s t := by
    ext i
    have (u : standardSimplex S X) : u i = 1 := by
      rw [← sum_eq_one u, Finset.sum_eq_single i _ (by simp)]
      intro j _ hj
      exact (hj (Subsingleton.elim j i)).elim
    simp [this]

instance [Unique X] : Unique (standardSimplex S X) where
  default := ⟨1, by simp, by simp⟩
  uniq := by subsingleton

end standardSimplex

namespace standardSimplex

variable {𝕜 X : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Fintype X] [Nonempty X]

/-- The barycenter of a standard simplex is the center of mass of
the set of vertices (equally weighted). -/
def barycenter : standardSimplex 𝕜 X :=
  ⟨fun i => (Fintype.card X : 𝕜)⁻¹, by simp [standardSimplex]⟩

/-- The barycenter of a standard simplex has coordinates `(Fintype.card X)⁻¹` at each index. -/
@[simp] theorem barycenter_apply (x : X) :
    (barycenter : standardSimplex 𝕜 X).val x = (Fintype.card X : 𝕜)⁻¹ := rfl


end standardSimplex
