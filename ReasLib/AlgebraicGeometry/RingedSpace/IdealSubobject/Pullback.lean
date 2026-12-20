/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Subobject.Limits
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of ideal subobjects on ringed spaces

This leaf owns inverse-image ideals and their universal properties.  Preservation of local
generation is isolated in `Pullback.LocalGeneration`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace IdealSubobject

set_option backward.isDefEq.respectTransparency.types false in
/-- The canonical map from the pullback of an ideal subobject to the source structure sheaf. -/
@[stacks 01HQ "ringed-space inverse-image ideal map"]
noncomputable def pullbackMap
    {X Y : RingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) :
    (Hom.pullback f).obj I.toModule ⟶
      (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  (Hom.pullback f).map I.arrow ≫
    SheafOfModules.pullbackObjUnitToUnit (Hom.toRingCatSheafHom f)

/-- The inverse-image ideal subobject along a morphism of ringed spaces. -/
@[stacks 01HQ "ringed-space inverse-image ideal"]
noncomputable def pullback
    {X Y : RingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) : IdealSubobject Y :=
  imageSubobject (I.pullbackMap f)

/-- The canonical factorization of the pulled-back ideal map through its image ideal. -/
@[stacks 01HQ "ringed-space inverse-image ideal factor"]
noncomputable abbrev pullbackFactor
    {X Y : RingedSpace.{u}} (I : IdealSubobject X) (f : Y ⟶ X) :
    (Hom.pullback f).obj I.toModule ⟶ (I.pullback f).toModule :=
  factorThruImageSubobject (I.pullbackMap f)

end IdealSubobject

end AlgebraicGeometry.RingedSpace
