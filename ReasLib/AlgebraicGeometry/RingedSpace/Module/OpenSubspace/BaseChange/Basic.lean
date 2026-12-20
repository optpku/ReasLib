/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Sections

/-!
# Base change for modules along an open inclusion

For a morphism of ringed spaces `f : X ⟶ Y` and an open subset `V` of `Y`, the two routes
around the open restriction square give naturally isomorphic pullback functors from modules on
`V` to modules on its inverse image in `X`. The mate of this isomorphism under the
pullback--pushforward adjunctions compares restricting the pushforward along `f` to `V` with
first restricting to the inverse image and then pushing forward along the restricted morphism.

The module also shows that two paths of section restrictions with the same endpoints induce
the same map on sections.
-/

@[expose] public section
open CategoryTheory TopologicalSpace Topology Opposite
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)

/-- The two explicitly defined additive section maps are inverse. -/
theorem sectionInv_hom (M : X.Modules) (W : Opens (Y.restrict V.isOpenEmbedding).carrier)
    (m : ((literalSource f V).obj M).val.obj (op W)) :
    sectionInv f V M W (sectionHom f V M W m) = m := by
  change (M.val.presheaf.map (eqToHom (sectionOpen_eq f V W).symm).op ≫
    M.val.presheaf.map (eqToHom (sectionOpen_eq f V W)).op) m = m
  rw [← Functor.map_comp]
  have h : (eqToHom (sectionOpen_eq f V W).symm).op ≫
      (eqToHom (sectionOpen_eq f V W)).op = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) m

/-- The reverse composite is also the identity on actual sections. -/
theorem sectionHom_inv (M : X.Modules) (W : Opens (Y.restrict V.isOpenEmbedding).carrier)
    (m : ((literalTarget f V).obj M).val.obj (op W)) :
    sectionHom f V M W (sectionInv f V M W m) = m := by
  change (M.val.presheaf.map (eqToHom (sectionOpen_eq f V W)).op ≫
    M.val.presheaf.map (eqToHom (sectionOpen_eq f V W).symm).op) m = m
  rw [← Functor.map_comp]
  have h : (eqToHom (sectionOpen_eq f V W)).op ≫
      (eqToHom (sectionOpen_eq f V W).symm).op = 𝟙 _ := Subsingleton.elim _ _
  rw [h]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) m

/-- Any two restriction paths with the same endpoints give the same section map. -/
theorem section_path_eq (M : X.Modules) {A B C D : (Opens X.carrier)ᵒᵖ}
    (i : A ⟶ B) (j : B ⟶ D) (k : A ⟶ C) (l : C ⟶ D) (m : M.val.obj A) :
    M.val.map j (M.val.map i m) = M.val.map l (M.val.map k m) :=
  (M.val.map_comp_apply i j m).symm.trans
    ((M.val.congr_map_apply (Subsingleton.elim _ _) m).trans (M.val.map_comp_apply k l m))

/-- Exact forward pullback square, agreeing with the previously certified construction. -/
def canonicalPullbackSquare :
    RingedSpace.Hom.pullback (Y.ofRestrict V.isOpenEmbedding) ⋙
        RingedSpace.Hom.pullback (restrictedMorphismToOpen f V) ≅
      RingedSpace.Hom.pullback f ⋙
        RingedSpace.Hom.pullback (X.ofRestrict (preimageOpen f V).isOpenEmbedding) :=
  (RingedSpace.Hom.pullbackCompIso (restrictedMorphismToOpen f V)
      (Y.ofRestrict V.isOpenEmbedding)).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback (square_fac f V)) ≪≫
      RingedSpace.Hom.pullbackCompIso (X.ofRestrict (preimageOpen f V).isOpenEmbedding) f

/-- The same specified canonical mate used in OpenBaseChangeCertified. -/
def canonicalComparison :
    RingedSpace.Hom.pushforward f ⋙ moduleRestrictionToOpen Y V ⟶
      moduleRestrictionToOpen X (preimageOpen f V) ⋙
        RingedSpace.Hom.pushforward (restrictedMorphismToOpen f V) :=
  (mateEquiv (RingedSpace.Hom.pullbackPushforwardAdjunction f)
    (RingedSpace.Hom.pullbackPushforwardAdjunction (restrictedMorphismToOpen f V))
    (canonicalPullbackSquare f V).hom)

end AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange
