module

public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Group.Defs
public import ReasLib.GroupTheory.FreeGroup.ElementaryNielsen

import all ReasLib.GroupTheory.FreeGroup.ElementaryNielsen

universe u v

public section

variable {F : Type u} [Group F] {X : Type v}

namespace FreeGroupBasis

/-- The set of indices whose chosen basis elements are moved by an automorphism. -/
def movedBasisSupport (basis : FreeGroupBasis X F) (α : MulAut F) : Set X :=
  {x | α (basis x) ≠ basis x}

private theorem finite_moved_one (basis : FreeGroupBasis X F) :
    (basis.movedBasisSupport (1 : MulAut F)).Finite := by
  refine Set.finite_empty.subset ?_
  intro x hx
  exact (hx (MulAut.one_apply F (basis x))).elim

private theorem finite_moved_mul (basis : FreeGroupBasis X F) {α β : MulAut F}
    (hα : (basis.movedBasisSupport α).Finite)
    (hβ : (basis.movedBasisSupport β).Finite) :
    (basis.movedBasisSupport (α * β)).Finite := by
  classical
  refine (hα.union hβ).subset ?_
  intro x hx
  by_cases ha : α (basis x) = basis x
  · by_cases hb : β (basis x) = basis x
    · have hfix : (α * β) (basis x) = basis x := by
        rw [MulAut.mul_apply, hb, ha]
      exact (hx hfix).elim
    · exact Or.inr hb
  · exact Or.inl ha

private theorem finite_moved_inv (basis : FreeGroupBasis X F) {α : MulAut F}
    (hα : (basis.movedBasisSupport α).Finite) :
    (basis.movedBasisSupport α⁻¹).Finite := by
  refine hα.subset ?_
  intro x hx h
  exact hx ((congrArg (fun z => α⁻¹ z) h).symm.trans (MulAut.inv_apply_self F α (basis x)))

/-- The subgroup of automorphisms that move only finitely many elements of a chosen basis. -/
def finiteMovedSubgroup (basis : FreeGroupBasis X F) : Subgroup (MulAut F) where
  carrier := {α | (basis.movedBasisSupport α).Finite}
  one_mem' := finite_moved_one basis
  mul_mem' := fun hα hβ ↦ finite_moved_mul basis hα hβ
  inv_mem' := fun hα ↦ finite_moved_inv basis hα

@[simp] theorem mem_finiteMovedSubgroup (basis : FreeGroupBasis X F) (α : MulAut F) :
    α ∈ basis.finiteMovedSubgroup ↔ (basis.movedBasisSupport α).Finite :=
  Iff.rfl

private def basisSubsetMap (b : FreeGroupBasis X F) (S : Set X) : FreeGroup S →* F :=
  b.repr.symm.toMonoidHom.comp (FreeGroup.map Subtype.val)

@[simp] private theorem basisSubsetMap_of (b : FreeGroupBasis X F) (S : Set X) (x : S) :
    basisSubsetMap b S (FreeGroup.of x) = b x :=
  rfl

private theorem basisSubsetMap_injective (b : FreeGroupBasis X F) (S : Set X) :
    Function.Injective (basisSubsetMap b S) :=
  b.repr.symm.injective.comp (FreeGroup.map_injective Subtype.val_injective)

private theorem subset_range_mono (b : FreeGroupBasis X F) {S T : Set X} (h : S ⊆ T) :
    (basisSubsetMap b S).range ≤ (basisSubsetMap b T).range := by
  let f : S → T := fun x ↦ ⟨x, h x.property⟩
  have he : (basisSubsetMap b T).comp (FreeGroup.map f) = basisSubsetMap b S := by
    apply FreeGroup.ext_hom
    intro x
    rfl
  rintro _ ⟨g, rfl⟩
  exact ⟨FreeGroup.map f g, DFunLike.congr_fun he g⟩

private theorem exists_finite_basisSubset (b : FreeGroupBasis X F) (g : F) :
    ∃ S : Set X, S.Finite ∧ g ∈ (basisSubsetMap b S).range := by
  obtain ⟨w, rfl⟩ := b.repr.symm.surjective g
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, Set.finite_empty, by simp⟩
  | of x =>
    exact ⟨{x}, Set.finite_singleton _, FreeGroup.of ⟨x, rfl⟩, rfl⟩
  | inv_of x ih =>
    obtain ⟨S, hS, hx⟩ := ih
    exact ⟨S, hS, by simpa using (basisSubsetMap b S).range.inv_mem hx⟩
  | mul a c ih₁ ih₂ =>
    obtain ⟨S, hS, ha⟩ := ih₁
    obtain ⟨T, hT, hc⟩ := ih₂
    exact ⟨S ∪ T, hS.union hT, by
      rw [map_mul]
      exact (basisSubsetMap b (S ∪ T)).range.mul_mem
        (subset_range_mono b Set.subset_union_left ha) (subset_range_mono b Set.subset_union_right hc)⟩

private noncomputable def extendOnBasis (b : FreeGroupBasis X F) (S : Set X)
    (f : FreeGroup S →* FreeGroup S) : F →* F := by
  classical
  exact b.lift fun i ↦ if hi : i ∈ S then basisSubsetMap b S (f (FreeGroup.of ⟨i, hi⟩)) else b i

@[simp] private theorem extendOnBasis_mem (b : FreeGroupBasis X F) (S : Set X)
    (f : FreeGroup S →* FreeGroup S) (i : S) :
    extendOnBasis b S f (b i) = basisSubsetMap b S (f (FreeGroup.of i)) := by
  simp [extendOnBasis, i.property]

@[simp] private theorem extendOnBasis_notMem (b : FreeGroupBasis X F) (S : Set X)
    (f : FreeGroup S →* FreeGroup S) {i : X} (hi : i ∉ S) :
    extendOnBasis b S f (b i) = b i := by
  simp [extendOnBasis, hi]

private theorem extendOnBasis_comp_subset (b : FreeGroupBasis X F) (S : Set X)
    (f : FreeGroup S →* FreeGroup S) :
    (extendOnBasis b S f).comp (basisSubsetMap b S) = (basisSubsetMap b S).comp f := by
  apply FreeGroup.ext_hom
  intro i
  simp

private theorem extendOnBasis_comp (b : FreeGroupBasis X F) (S : Set X)
    (f g : FreeGroup S →* FreeGroup S) :
    extendOnBasis b S (f.comp g) = (extendOnBasis b S f).comp (extendOnBasis b S g) := by
  apply b.ext_hom
  intro i
  by_cases hi : i ∈ S
  · let j : S := ⟨i, hi⟩
    change extendOnBasis b S (f.comp g) (b j) =
      ((extendOnBasis b S f).comp (extendOnBasis b S g)) (b j)
    simpa only [MonoidHom.comp_apply, extendOnBasis_mem] using
      (DFunLike.congr_fun (extendOnBasis_comp_subset b S f) (g (FreeGroup.of j))).symm
  · simp [hi]

private theorem extendOnBasis_id (b : FreeGroupBasis X F) (S : Set X) :
    extendOnBasis b S (MonoidHom.id _) = MonoidHom.id _ := by
  apply b.ext_hom
  intro i
  by_cases hi : i ∈ S
  · exact extendOnBasis_mem b S _ ⟨i, hi⟩
  · simp [hi]

private noncomputable def extendAut (b : FreeGroupBasis X F) (S : Set X) :
    MulAut (FreeGroup S) →* MulAut F where
  toFun α := MonoidHom.toMulEquiv (extendOnBasis b S α.toMonoidHom)
    (extendOnBasis b S α.symm.toMonoidHom)
    (by rw [← extendOnBasis_comp, show α.symm.toMonoidHom.comp α.toMonoidHom = MonoidHom.id _ by ext z; simp, extendOnBasis_id])
    (by rw [← extendOnBasis_comp, show α.toMonoidHom.comp α.symm.toMonoidHom = MonoidHom.id _ by ext z; simp, extendOnBasis_id])
  map_one' := MulEquiv.toMonoidHom_injective (extendOnBasis_id b S)
  map_mul' α β := by
    apply MulEquiv.toMonoidHom_injective
    exact extendOnBasis_comp b S α.toMonoidHom β.toMonoidHom

private theorem extendAut_mem (b : FreeGroupBasis X F) (S : Set X)
    {α : MulAut (FreeGroup S)}
    (hα : α ∈ (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup) :
    extendAut b S α ∈ b.elementaryNielsenAutomorphismSubgroup := by
  have hle : (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup ≤
      b.elementaryNielsenAutomorphismSubgroup.comap (extendAut b S) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨i, rfl⟩ | ⟨⟨⟨i, j⟩, hij⟩, rfl⟩)
    · have he : extendAut b S ((FreeGroupBasis.ofFreeGroup S).elementaryNielsenInversion i) =
          b.elementaryNielsenInversion i := by
        apply MulEquiv.toMonoidHom_injective
        apply b.ext_hom
        intro k
        change extendOnBasis b S _ (b k) = _
        by_cases hk : k ∈ S
        · let l : S := ⟨k, hk⟩
          change extendOnBasis b S _ (b l) = _
          rw [extendOnBasis_mem]
          simp only [MulEquiv.coe_toMonoidHom]
          by_cases hli : l = i
          · rw [hli]
            have hk' : k = i.val := congrArg Subtype.val hli
            rw [hk']
            rw [← FreeGroupBasis.ofFreeGroup_apply i, elementaryNielsenInversion_apply_self]
            simp
          · have hne : (l : X) ≠ i := fun h ↦ hli (Subtype.ext h)
            rw [← FreeGroupBasis.ofFreeGroup_apply l]
            rw [elementaryNielsenInversion_apply_of_ne _ hli]
            simp [show k ≠ i.val from hne]
            rfl
        · have hne : k ≠ i := fun h ↦ hk (h ▸ i.property)
          simp [hk, hne]
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      rw [he]
      exact b.elementaryNielsenInversion_mem_subgroup i
    · have hij' : (i : X) ≠ j := fun h ↦ hij (Subtype.ext h)
      have he : extendAut b S ((FreeGroupBasis.ofFreeGroup S).elementaryNielsenTransvection i j hij) =
          b.elementaryNielsenTransvection i j hij' := by
        apply MulEquiv.toMonoidHom_injective
        apply b.ext_hom
        intro k
        change extendOnBasis b S _ (b k) = _
        by_cases hk : k ∈ S
        · let l : S := ⟨k, hk⟩
          change extendOnBasis b S _ (b l) = _
          rw [extendOnBasis_mem]
          simp only [MulEquiv.coe_toMonoidHom]
          by_cases hli : l = i
          · rw [hli]
            have hk' : k = i.val := congrArg Subtype.val hli
            rw [hk']
            rw [← FreeGroupBasis.ofFreeGroup_apply i, elementaryNielsenTransvection_apply_fst]
            simp
          · have hne : (l : X) ≠ i := fun h ↦ hli (Subtype.ext h)
            rw [← FreeGroupBasis.ofFreeGroup_apply l]
            rw [elementaryNielsenTransvection_apply_of_ne _ i j hij hli]
            simp [show k ≠ i.val from hne]
            rfl
        · have hne : k ≠ i := fun h ↦ hk (h ▸ i.property)
          simp [hk, hne]
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      rw [he]
      exact b.elementaryNielsenTransvection_mem_subgroup i j hij'
  exact hle hα

/-- Every elementary Nielsen automorphism fixes all but finitely many basis elements. -/
theorem elementaryNielsenAutomorphismSubgroup_le_finiteMovedSubgroup
    (basis : FreeGroupBasis X F) :
    basis.elementaryNielsenAutomorphismSubgroup ≤ basis.finiteMovedSubgroup := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨i, rfl⟩ | ⟨⟨⟨i, j⟩, hij⟩, rfl⟩)
  · exact (Set.finite_singleton i).subset fun k hk ↦ by
      by_contra h
      exact hk (basis.elementaryNielsenInversion_apply_of_ne h)
  · exact (Set.finite_singleton i).subset fun k hk ↦ by
      by_contra h
      exact hk (basis.elementaryNielsenTransvection_apply_of_ne i j hij h)

/-- Generation on finite basis subsets implies generation of the finite-support subgroup. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_finiteMovedSubgroup
    (basis : FreeGroupBasis X F)
    (hfiniteGeneration : ∀ S : Set X, S.Finite →
      (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup = ⊤) :
    basis.elementaryNielsenAutomorphismSubgroup = basis.finiteMovedSubgroup := by
  classical
  apply le_antisymm (basis.elementaryNielsenAutomorphismSubgroup_le_finiteMovedSubgroup)
  intro α hα
  let M := basis.movedBasisSupport α
  have hM : M.Finite := hα
  choose T hT hTf using fun i : M ↦ exists_finite_basisSubset basis (α (basis i))
  choose R hR hRf using fun i : M ↦ exists_finite_basisSubset basis (α⁻¹ (basis i))
  let S := M ∪ (⋃ i : M, T i) ∪ ⋃ i : M, R i
  letI : Finite M := hM
  have hS : S.Finite := (hM.union (Set.finite_iUnion hT)).union (Set.finite_iUnion hR)
  let e := MonoidHom.ofInjective (basisSubsetMap_injective basis S)
  have moved {i : X} (hi : i ∉ M) : α (basis i) = basis i := not_not.mp hi
  have inv_fixed {i : X} (hi : i ∉ M) : α⁻¹ (basis i) = basis i := by
    apply α.injective
    simpa using (moved hi).symm
  have hgen (i : S) : α (basis i) ∈ (basisSubsetMap basis S).range := by
    by_cases hi : i.val ∈ M
    · exact subset_range_mono basis (fun x hx ↦ Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩))) (hTf ⟨i, hi⟩)
    · exact ⟨FreeGroup.of i, (basisSubsetMap_of basis S i).trans (moved hi).symm⟩
  have hgenInv (i : S) : α⁻¹ (basis i) ∈ (basisSubsetMap basis S).range := by
    by_cases hi : i.val ∈ M
    · exact subset_range_mono basis (fun x hx ↦ Or.inr
        (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)) (hRf ⟨i, hi⟩)
    · exact ⟨FreeGroup.of i, (basisSubsetMap_of basis S i).trans (inv_fixed hi).symm⟩
  have preserve (β : MulAut F)
      (hb : ∀ i : S, β (basis i) ∈ (basisSubsetMap basis S).range)
      (w : FreeGroup S) : β (basisSubsetMap basis S w) ∈ (basisSubsetMap basis S).range := by
    induction w using FreeGroup.induction_on with
    | one => simp
    | of i => simpa using hb i
    | inv_of i ih => simpa using (basisSubsetMap basis S).range.inv_mem ih
    | mul a b ha hb => simpa using (basisSubsetMap basis S).range.mul_mem ha hb
  let restrict (β : MulAut F) (hb : ∀ i : S, β (basis i) ∈ (basisSubsetMap basis S).range) :
      FreeGroup S →* FreeGroup S :=
    e.symm.toMonoidHom.comp ((β.toMonoidHom.comp (basisSubsetMap basis S)).codRestrict _
      (preserve β hb))
  have hrestrict (β : MulAut F) (hb) (w : FreeGroup S) :
      basisSubsetMap basis S (restrict β hb w) = β (basisSubsetMap basis S w) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, preserve β hb w⟩)
  let γ : MulAut (FreeGroup S) := MonoidHom.toMulEquiv (restrict α hgen) (restrict α⁻¹ hgenInv)
    (by ext w; apply basisSubsetMap_injective basis S; simp [MonoidHom.comp_apply, hrestrict])
    (by ext w; apply basisSubsetMap_injective basis S; simp [MonoidHom.comp_apply, hrestrict])
  have hγ : γ ∈ (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup := by
    rw [hfiniteGeneration S hS]
    trivial
  have he : extendAut basis S γ = α := by
    apply MulEquiv.toMonoidHom_injective
    apply basis.ext_hom
    intro k
    change extendOnBasis basis S γ.toMonoidHom (basis k) = α (basis k)
    by_cases hk : k ∈ S
    · let i : S := ⟨k, hk⟩
      change extendOnBasis basis S γ.toMonoidHom (basis i) = α (basis i)
      rw [extendOnBasis_mem]
      change basisSubsetMap basis S (restrict α hgen (FreeGroup.of i)) = _
      rw [hrestrict α hgen, basisSubsetMap_of]
    · rw [extendOnBasis_notMem _ _ _ hk]
      exact (moved (fun h ↦ hk (Or.inl (Or.inl h)))).symm
  rw [← he]
  exact extendAut_mem basis S hγ

/-- Under generation on finite basis subsets, membership is equivalent to finite moved support. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_iff
  (basis : FreeGroupBasis X F) (α : MulAut F)
    (hfiniteGeneration : ∀ S : Set X, S.Finite →
      (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup = ⊤) :
  α ∈ basis.elementaryNielsenAutomorphismSubgroup ↔ (basis.movedBasisSupport α).Finite := by
  rw [elementaryNielsenAutomorphismSubgroup_eq_finiteMovedSubgroup basis hfiniteGeneration,
    FreeGroupBasis.mem_finiteMovedSubgroup]

/-- The elementary Nielsen subgroup consists of the automorphisms of finite moved support. -/
theorem elementaryNielsenAutomorphismSubgroup_eq_finiteMoved
    (basis : FreeGroupBasis X F) :
    basis.elementaryNielsenAutomorphismSubgroup = basis.finiteMovedSubgroup :=
  basis.elementaryNielsenAutomorphismSubgroup_eq_finiteMovedSubgroup fun S hS ↦ by
    letI : Finite S := hS
    exact (FreeGroupBasis.ofFreeGroup S).elementaryNielsenAutomorphismSubgroup_eq_top

/-- An automorphism is elementary Nielsen exactly when it moves finitely many basis elements. -/
theorem mem_elementaryNielsenAutomorphismSubgroup_iff_finite
    (basis : FreeGroupBasis X F) (α : MulAut F) :
    α ∈ basis.elementaryNielsenAutomorphismSubgroup ↔ (basis.movedBasisSupport α).Finite := by
  rw [basis.elementaryNielsenAutomorphismSubgroup_eq_finiteMoved,
    basis.mem_finiteMovedSubgroup]

end FreeGroupBasis
