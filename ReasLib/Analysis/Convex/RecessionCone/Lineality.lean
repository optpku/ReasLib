/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Analysis.Convex.RecessionCone.AffineSubspace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Algebra.CharP.Invertible

/-!
# Lineality and rank of convex sets

The lineality space consists of the directions whose two signs lie in the
recession cone. For a nonempty convex set this is the subspace of
translation-invariant directions. The rank is the affine dimension minus
the dimension of this subspace. Rank zero characterizes nonempty affine
subspaces among convex sets, and a nonzero lineality direction rules out
extreme points.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped Pointwise

/-- If every `x ∈ C` satisfies `x + y ∈ C`, then the translation of `C` by `y` stays in `C`. -/
lemma image_add_subset_of_add_mem {E : Type*} [Add E]
    {C : Set E} {y : E} (h : ∀ x ∈ C, x + y ∈ C) :
    Set.image (fun x => x + y) C ⊆ C := by
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  exact h x hx

/-- If every `x ∈ C` satisfies `x - y ∈ C`, then `C` is contained in its translation by `y`. -/
lemma subset_image_add_of_sub_mem {E : Type*} [AddGroup E]
    {C : Set E} {y : E} (h : ∀ x ∈ C, x + (-y) ∈ C) :
    C ⊆ Set.image (fun x => x + y) C := by
  intro x hx
  refine ⟨x + (-y), h x hx, ?_⟩
  simp [add_assoc]

/-- If `C` is invariant under translation by `y`, then `C` is closed under adding `y` and `-y`. -/
lemma add_mem_of_image_eq {E : Type*} [AddGroup E]
    {C : Set E} {y : E}
    (hEq : Set.image (fun x => x + y) C = C) :
    (∀ x ∈ C, x + y ∈ C) ∧ (∀ x ∈ C, x + (-y) ∈ C) := by
  constructor
  · intro x hx
    have hx' : x + y ∈ Set.image (fun x => x + y) C := ⟨x, hx, rfl⟩
    simpa [hEq] using hx'
  · intro x hx
    have hx' : x ∈ Set.image (fun x => x + y) C := by
      simpa [hEq] using hx
    rcases hx' with ⟨x0, hx0, hx0eq⟩
    have : x + (-y) = x0 := by
      calc
        x + (-y) = (x0 + y) + (-y) := congrArg (fun z : E => z + (-y)) hx0eq.symm
        _ = x0 := by simp [add_assoc]
    simpa [this] using hx0

/-- For a nonempty convex set, the lineality space (the intersection of the recession
cone with its negative) consists of the directions whose translations fix the set. -/
theorem linealitySpace_eq_translation {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) :
    (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C =
      { y : EuclideanSpace Real (Fin n) | Set.image (fun x => x + y) C = C } := by
  ext y
  constructor
  · intro hy
    rcases hy with ⟨hyneg, hypos⟩
    have hypos' : ∀ x ∈ C, x + y ∈ C := by
      simpa [Set.rayRecessionCone_eq_add_mem (C := C) hCconv] using hypos
    have hyneg' : ∀ x ∈ C, x + (-y) ∈ C := by
      have hyneg_mem : -y ∈ Set.rayRecessionCone ℝ C := by
        simpa using hyneg
      simpa [Set.rayRecessionCone_eq_add_mem (C := C) hCconv] using hyneg_mem
    apply Set.Subset.antisymm
    · exact image_add_subset_of_add_mem (C := C) (y := y) hypos'
    · exact subset_image_add_of_sub_mem (C := C) (y := y) hyneg'
  · intro hy
    have hy' :
        (∀ x ∈ C, x + y ∈ C) ∧ (∀ x ∈ C, x + (-y) ∈ C) :=
      add_mem_of_image_eq (C := C) (y := y) hy
    rcases hy' with ⟨hypos, hyneg⟩
    have hypos_mem : y ∈ Set.rayRecessionCone ℝ C := by
      simpa [Set.rayRecessionCone_eq_add_mem (C := C) hCconv] using hypos
    have hyneg_mem : -y ∈ Set.rayRecessionCone ℝ C := by
      simpa [Set.rayRecessionCone_eq_add_mem (C := C) hCconv] using hyneg
    have hyneg_mem' : y ∈ -Set.rayRecessionCone ℝ C := by
      simpa using hyneg_mem
    exact ⟨hyneg_mem', hypos_mem⟩

/-- The rank of a Euclidean set is its affine dimension minus the dimension of
the span of its lineality directions. -/
@[expose] noncomputable def Set.rank {n : Nat} (C : Set (EuclideanSpace Real (Fin n))) : Nat :=
  Module.finrank Real (affineSpan Real C).direction -
    Module.finrank Real (Submodule.span Real ((-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C))

/-- The lineality space of a Euclidean set is the intersection of the negative
of its recession cone with the recession cone itself. -/
@[expose] def Set.linealitySpace {n : Nat} (C : Set (EuclideanSpace Real (Fin n))) :
    Set (EuclideanSpace Real (Fin n)) :=
  (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C

/-- If the recession cone equals the set, then the lineality space is `C ∩ -C`. -/
lemma Set.linealitySpace_eq_inter_of_recessionCone_eq {n : Nat}
    {C : Set (EuclideanSpace Real (Fin n))} (hcone : Set.rayRecessionCone ℝ C = C) :
    Set.linealitySpace C = C ∩ -C := by
  simp [Set.linealitySpace, hcone, Set.inter_comm]

/-- A direction `y` is a linear direction of `C` if it belongs to the lineality space of `C`. -/
@[expose] def Set.IsLinearDirection {n : Nat} (C : Set (EuclideanSpace Real (Fin n)))
    (y : EuclideanSpace Real (Fin n)) : Prop :=
  y ∈ Set.linealitySpace C

/-- The lineality of `C` is the dimension of the span of its lineality space. -/
@[expose] noncomputable def Set.lineality {n : Nat} (C : Set (EuclideanSpace Real (Fin n))) : Nat :=
  Module.finrank Real (Submodule.span Real (Set.linealitySpace C))

/-- The signed recession intersection is the carrier of the all-scalars lineality submodule. -/
theorem Set.linealitySpace_eq_coe_linealitySubmodule {n : Nat}
    (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set.linealitySpace C = (linealitySubmodule ℝ C : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [coe_linealitySubmodule, linealitySpace_eq_recessionCone_inter_neg, Set.linealitySpace,
    Set.inter_comm]
  rfl

/-- The lineality space of a convex set is a submodule. -/
lemma linealitySpace_isSubmodule {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCconv : Convex Real C) :
    ∃ L : Submodule Real (EuclideanSpace Real (Fin n)), (L : Set _) = Set.linealitySpace C :=
  ⟨linealitySubmodule ℝ C, (Set.linealitySpace_eq_coe_linealitySubmodule C).symm⟩

/-- The lineality space of a nonempty convex set lies in the direction of its affine span. -/
lemma linealitySpace_subset_direction_affineSpan {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) :
    Set.linealitySpace C ⊆ (affineSpan Real C).direction := by
  rw [Set.linealitySpace_eq_coe_linealitySubmodule]
  exact linealitySubmodule_le_direction_of_nonempty_set hCne

/-- For a nonempty convex set of rank zero, the affine span direction is its lineality submodule. -/
lemma direction_eq_linealitySpace_of_rank_eq_zero {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) (hrank : Set.rank C = 0) :
    ∃ L : Submodule Real (EuclideanSpace Real (Fin n)),
      (L : Set _) = Set.linealitySpace C ∧ (affineSpan Real C).direction = L := by
  rcases linealitySpace_isSubmodule (C := C) hCconv with ⟨L, hL⟩
  have hsubset : Set.linealitySpace C ⊆ (affineSpan Real C).direction :=
    linealitySpace_subset_direction_affineSpan (C := C) hCne hCconv
  have hspan_le :
      Submodule.span Real (Set.linealitySpace C) ≤ (affineSpan Real C).direction :=
    Submodule.span_le.2 hsubset
  have hle :
      Module.finrank Real (affineSpan Real C).direction ≤
        Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) := by
    have hrank' :
        Module.finrank Real (affineSpan Real C).direction -
            Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) = 0 := by
      simpa [Set.rank, Set.linealitySpace] using! hrank
    exact (Nat.sub_eq_zero_iff_le).1 hrank'
  have hspan_eq :
      Submodule.span Real (Set.linealitySpace C) = (affineSpan Real C).direction :=
    Submodule.eq_of_le_of_finrank_le hspan_le hle
  have hspan_eq_L : Submodule.span Real (Set.linealitySpace C) = L := by
    simpa [hL] using (Submodule.span_eq (p := L))
  have hdir_eq : (affineSpan Real C).direction = L := by
    calc
      (affineSpan Real C).direction =
          Submodule.span Real (Set.linealitySpace C) := by
            simpa using hspan_eq.symm
      _ = L := hspan_eq_L
  exact ⟨L, hL, hdir_eq⟩

/-- A nonempty convex set of rank zero is a translate of its lineality space by a point in the set. -/
lemma C_eq_translate_linealitySpace {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) (hrank : Set.rank C = 0) :
    ∃ x0 ∈ C, C = (fun v => x0 + v) '' Set.linealitySpace C := by
  rcases hCne with ⟨x0, hx0⟩
  have hCne' : C.Nonempty := ⟨x0, hx0⟩
  rcases direction_eq_linealitySpace_of_rank_eq_zero (C := C) hCne' hCconv hrank with
    ⟨L, hL, hdir_eq⟩
  have htrans : Set.image (fun v => x0 + v) (Set.linealitySpace C) ⊆ C := by
    intro x hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [Set.linealitySpace_eq_coe_linealitySubmodule, SetLike.mem_coe,
      mem_linealitySubmodule_iff, mem_linealitySpace_iff] at hy
    simpa using hy hx0 1
  have hsubset : C ⊆ Set.image (fun v => x0 + v) (Set.linealitySpace C) := by
    intro x hx
    have hx0' : x0 ∈ affineSpan Real C := subset_affineSpan (k := Real) (s := C) hx0
    have hx' : x ∈ affineSpan Real C := subset_affineSpan (k := Real) (s := C) hx
    have hdir : x -ᵥ x0 ∈ (affineSpan Real C).direction :=
      AffineSubspace.vsub_mem_direction (s := affineSpan Real C) hx' hx0'
    have hdir' : x - x0 ∈ L := by
      have hdir'' : x - x0 ∈ (affineSpan Real C).direction := by
        simpa [vsub_eq_sub] using hdir
      simpa [hdir_eq] using hdir''
    have hlin : x - x0 ∈ Set.linealitySpace C := by
      rw [← hL]
      exact hdir'
    refine ⟨x - x0, hlin, ?_⟩
    simp
  refine ⟨x0, hx0, ?_⟩
  exact Set.Subset.antisymm hsubset htrans

/-- A nonempty affine subspace has rank zero. -/
lemma rank_affineSubspace_eq_zero {n : Nat}
    (M : AffineSubspace Real (EuclideanSpace Real (Fin n)))
    (hM : (M : Set (EuclideanSpace Real (Fin n))).Nonempty) :
    Set.rank (M : Set (EuclideanSpace Real (Fin n))) = 0 := by
  have hrec : Set.rayRecessionCone ℝ (M : Set (EuclideanSpace Real (Fin n))) =
      (M.direction : Set (EuclideanSpace Real (Fin n))) :=
    recessionCone_affineSubspace_eq_direction M hM M.direction rfl
  have hneg :
      (- (M.direction : Set (EuclideanSpace Real (Fin n)))) =
        (M.direction : Set (EuclideanSpace Real (Fin n))) := by
    ext y
    constructor
    · intro hy
      have hy' : -y ∈ M.direction := by simpa using hy
      exact (M.direction.neg_mem_iff).1 hy'
    · intro hy
      have hy' : -y ∈ M.direction := (M.direction.neg_mem_iff).2 hy
      simpa using hy'
  have hlin :
      (-Set.rayRecessionCone ℝ (M : Set (EuclideanSpace Real (Fin n)))) ∩
          Set.rayRecessionCone ℝ (M : Set (EuclideanSpace Real (Fin n))) =
        (M.direction : Set (EuclideanSpace Real (Fin n))) := by
    simp [hrec, hneg]
  have hspan : affineSpan Real (M : Set (EuclideanSpace Real (Fin n))) = M := by
    simp
  have hdir :
      (affineSpan Real (M : Set (EuclideanSpace Real (Fin n)))).direction = M.direction := by
    simp [hspan]
  have hrank0 :
      Set.rank (M : Set (EuclideanSpace Real (Fin n))) =
        Module.finrank Real (affineSpan Real (M : Set (EuclideanSpace Real (Fin n)))).direction -
          Module.finrank Real
            (Submodule.span Real
              ((-Set.rayRecessionCone ℝ (M : Set (EuclideanSpace Real (Fin n)))) ∩
                Set.rayRecessionCone ℝ (M : Set (EuclideanSpace Real (Fin n))))) := rfl
  have hrank1 := hrank0
  rw [hdir] at hrank1
  have hrank2 := hrank1
  rw [hlin] at hrank2
  have hspan_eq' : Submodule.span Real (M.direction : Set _) = M.direction := by
    simp
  have hrank3 := hrank2
  rw [hspan_eq'] at hrank3
  simpa using hrank3

/-- The rank of a nonempty convex set equals its affine dimension if and only if the lineality span has dimension zero. -/
lemma rank_eq_dim_iff_lineality_finrank_zero {n : Nat} {C : Set (EuclideanSpace Real (Fin n))}
    (hCne : C.Nonempty) (hCconv : Convex Real C) :
    Set.rank C = Module.finrank Real (affineSpan Real C).direction ↔
      Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) = 0 := by
  have hsubset : Set.linealitySpace C ⊆ (affineSpan Real C).direction :=
    linealitySpace_subset_direction_affineSpan (C := C) hCne hCconv
  have hspan_le :
      Submodule.span Real (Set.linealitySpace C) ≤ (affineSpan Real C).direction :=
    Submodule.span_le.2 hsubset
  have hfin_le :
      Module.finrank Real (Submodule.span Real (Set.linealitySpace C)) ≤
        Module.finrank Real (affineSpan Real C).direction :=
    Submodule.finrank_mono hspan_le
  change _ - Module.finrank ℝ (Submodule.span ℝ (Set.linealitySpace C)) = _ ↔ _
  constructor
  · intro hrank
    have hEq := (Nat.sub_eq_iff_eq_add hfin_le).1 hrank
    have hCancel :
        Module.finrank ℝ (affineSpan ℝ C).direction + 0 =
          Module.finrank ℝ (affineSpan ℝ C).direction +
            Module.finrank ℝ (Submodule.span ℝ (Set.linealitySpace C)) := by
      rw [Nat.add_zero]
      exact hEq
    exact (Nat.add_left_cancel hCancel).symm
  · intro hzero
    rw [hzero, Nat.sub_zero]

open scoped BigOperators in
/-- If a finite family shares a recession cone, each term of a zero sum of
directions in that cone belongs to the corresponding member's lineality space. -/
lemma Set.linealitySpace_of_sum_zero_same_recession {n : Nat} {ι : Type*} [Fintype ι]
    (C : ι → Set (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ i, Set.rayRecessionCone ℝ (C i) = K) :
    ∀ z : ι → EuclideanSpace ℝ (Fin n),
      (∀ i, z i ∈ K) → (∑ i, z i) = 0 → ∀ i, z i ∈ Set.linealitySpace (C i) := by
  classical
  intro z hz hsum i
  have hzrec (j : ι) : z j ∈ Set.rayRecessionCone ℝ (C i) := by
    rw [hK i]
    exact hz j
  have herase : z i + ∑ j ∈ Finset.univ.erase i, z j = 0 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans hsum
  have hneg : (∑ j ∈ Finset.univ.erase i, z j) = -z i := eq_neg_of_add_eq_zero_right herase
  have hmem : (∑ j ∈ Finset.univ.erase i, z j) ∈ Set.rayRecessionCone ℝ (C i) :=
    sum_mem (S := Set.rayRecessionPointedCone ℝ (C i)) fun j _ => hzrec j
  rw [hneg] at hmem
  exact ⟨Set.mem_neg.mpr hmem, hzrec i⟩

/-- Adding or subtracting a lineality direction from a point of a convex set stays in the set. -/
lemma add_sub_mem_of_mem_linealitySpace {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) {v x : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ Set.linealitySpace C) (hx : x ∈ C) :
    x + v ∈ C ∧ x - v ∈ C := by
  have hvpos : v ∈ Set.rayRecessionCone ℝ C := hv.2
  have hvneg : -v ∈ Set.rayRecessionCone ℝ C := Set.mem_neg.mp hv.1
  rw [Set.rayRecessionCone_eq_add_mem hC] at hvpos hvneg
  exact ⟨hvpos x hx, by simpa only [sub_eq_add_neg] using hvneg x hx⟩

/-- A convex set with a nonzero lineality direction has no extreme points. -/
lemma not_mem_extremePoints_of_exists_nonzero_lineality {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {v : EuclideanSpace ℝ (Fin n)} (hv0 : v ≠ 0) (hvL : v ∈ Set.linealitySpace C) :
    ∀ x, x ∉ C.extremePoints ℝ := by
  intro x hxext
  have hxC : x ∈ C := hxext.1
  have hxaddsub :
      x + v ∈ C ∧ x - v ∈ C :=
    add_sub_mem_of_mem_linealitySpace (n := n) (C := C) hC hvL hxC
  have hxseg : x ∈ openSegment ℝ (x + v) (x - v) :=
    mem_openSegment_add_sub x v
  have hxleft : x + v = x :=
    hxext.2 (x₁ := x + v) hxaddsub.1 (x₂ := x - v) hxaddsub.2 hxseg
  have hvzero : v = 0 := by
    have hxleft' : x + v = x + 0 := by
      simpa using hxleft
    exact add_left_cancel hxleft'
  exact hv0 hvzero

/-- A convex set whose lineality space contains a nonzero vector has an empty set of extreme points. -/
theorem extremePoints_eq_empty_of_linealitySpace_nontrivial {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (hC : Convex ℝ C)
    (hL : ∃ y : EuclideanSpace ℝ (Fin n), y ≠ 0 ∧ y ∈ Set.linealitySpace C) :
    C.extremePoints ℝ = ∅ := by
  classical
  rcases hL with ⟨v, hv0, hvL⟩
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  exact not_mem_extremePoints_of_exists_nonzero_lineality (n := n) (C := C) hC hv0 hvL x hx

/-- A real linear equivalence preserves the absence of nonzero directions that recede
with both signs. -/
theorem noLines_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) {C : Set E}
    (hNoLines : ¬ ∃ y : E, y ≠ 0 ∧ y ∈ (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C) :
    ¬ ∃ y : F, y ≠ 0 ∧
      y ∈ (-Set.rayRecessionCone ℝ (e '' C)) ∩ Set.rayRecessionCone ℝ (e '' C) := by
  rintro ⟨y, hyne, hy⟩
  have hpos := hy.2
  have hneg := Set.mem_neg.mp hy.1
  rw [Set.rayRecessionCone_image_linearEquiv] at hpos hneg
  obtain ⟨v, hv, hvy⟩ := hpos
  obtain ⟨w, hw, hwy⟩ := hneg
  have hwv : w = -v := e.injective (by rw [hwy, map_neg, hvy])
  have hvne : v ≠ 0 := by
    intro hvzero
    apply hyne
    rw [← hvy, hvzero, map_zero]
  exact hNoLines ⟨v, hvne, Set.mem_neg.mpr (hwv ▸ hw), hv⟩

/-- If the recession cone is the singleton zero, no nonzero direction recedes with both signs. -/
lemma noLines_of_recessionCone_eq_singleton_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hrec : Set.rayRecessionCone ℝ C = {0}) :
    ¬ ∃ y : E, y ≠ 0 ∧ y ∈ (-Set.rayRecessionCone ℝ C) ∩ Set.rayRecessionCone ℝ C := by
  rintro ⟨y, hyne, _, hy⟩
  rw [hrec] at hy
  exact hyne (Set.mem_singleton_iff.mp hy)
