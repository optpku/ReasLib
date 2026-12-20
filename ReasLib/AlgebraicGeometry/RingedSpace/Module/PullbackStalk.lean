/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of module-sheaf stalks on ringed spaces

This file owns the concrete scalar-extension comparison between a pulled-back module sheaf and
its stalk.  General sheaf and presheaf comparison infrastructure remains in the neutral support
modules it imports.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)

/-- The topological inverse image of a module sheaf, before extending scalars to the structure
sheaf of the source ringed space. -/
@[stacks 03D6 "topological inverse image of a module sheaf"]
noncomputable abbrev inverseImageModule (𝒢 : Y.Modules) :
    SheafOfModules (TopCat.Sheaf.pullbackRing f.hom.base Y.sheaf).ringSheafOfComm := by
  letI := SheafOfModules.SiteSized.pushforwardIsRightAdjoint (F := Opens.map f.hom.base)
    (S := Y.ringCatSheaf)
    (R := (TopCat.Sheaf.pullbackRing f.hom.base Y.sheaf).ringSheafOfComm)
    (TopCat.Sheaf.commRingSheafPullbackUnit f.hom.base Y.sheaf)
  exact (SheafOfModules.pullback.{u} (F := Opens.map f.hom.base)
    (S := Y.ringCatSheaf)
    (R := (TopCat.Sheaf.pullbackRing f.hom.base Y.sheaf).ringSheafOfComm)
    (TopCat.Sheaf.commRingSheafPullbackUnit f.hom.base Y.sheaf)).obj 𝒢

/-- The map from the stalk of the inverse-image structure sheaf to the structure-sheaf stalk
of the source ringed space. -/
@[stacks 008H "inverse-image structure map on stalks"]
noncomputable abbrev inverseImageStalkMap (x : X) :
    (TopCat.Sheaf.pullbackRing f.hom.base Y.sheaf).presheaf.stalk x →+*
      X.presheaf.stalk x :=
  (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (inverseImageStructureSheafHomComm f).hom).hom)

/-- The additive stalk map underlying the pullback comparison, obtained from the unit of the
pullback–pushforward adjunction for module sheaves. -/
@[stacks 05V5 "ringed-space module pullback stalk scalar-extension unit"]
noncomputable abbrev pullbackStalkUnitHom (𝒢 : Y.Modules) (x : X) :
    TopCat.Presheaf.stalk 𝒢.val.presheaf (f.hom.base x) ⟶
      TopCat.Presheaf.stalk ((pullback f).obj 𝒢).val.presheaf x := by
  let unit : 𝒢.val.presheaf ⟶
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} f.hom.base).obj
        ((pullback f).obj 𝒢).val.presheaf :=
    ((SheafOfModules.toSheaf Y.ringCatSheaf).map
      ((RingedSpace.Hom.pullbackPushforwardAdjunction f).unit.app 𝒢)).hom
  exact (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (f.hom.base x)).map unit ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} f.hom.base
      ((pullback f).obj 𝒢).val.presheaf x

/- Proof strategy: represent `r` and `m` by germs on a common neighbourhood of `f.hom.base x`.
Use `TopCat.Presheaf.stalkFunctor_map_germ_apply` and
`TopCat.Presheaf.stalkPushforward_germ` to compute `pullbackStalkUnitHom` on that germ, then use
the sectionwise linearity of the unit of
`SheafOfModules.pullbackPushforwardAdjunction (RingedSpace.Hom.toRingCatSheafHom f)`.  Rewrite the
resulting scalar map with `PresheafedSpace.stalkMap_germ` and the defining adjunction equation for
`RingedSpace.Hom.toRingCatSheafHom f`; these identify it with `f.hom.stalkMap x`. -/

end AlgebraicGeometry.RingedSpace.Hom
