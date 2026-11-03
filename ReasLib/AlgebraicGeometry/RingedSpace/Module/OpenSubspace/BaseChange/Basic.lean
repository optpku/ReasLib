/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Linear

@[expose] public section
open CategoryTheory TopologicalSpace Topology Opposite
open AlgebraicGeometry AlgebraicGeometry.RingedSpace
noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)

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
    (canonicalPullbackSquare f V).hom).natTrans

end AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange
