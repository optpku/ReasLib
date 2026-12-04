/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Linear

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
