/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.Transitivity
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Functoriality
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Base change for naive cotangent complexes of schemes

A commutative square of schemes induces a canonical morphism from the pullback of the naive
cotangent complex of its right edge to the naive cotangent complex of its left edge.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace NaiveCotangent.BaseChange

variable {X X' Y Y' : _root_.AlgebraicGeometry.Scheme.{u}}
variable {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The coefficient-sheaf morphism underlying naive-cotangent base change for a commutative
square of schemes. -/
noncomputable def coefficientMap (sq : CommSq g' f' f g) :
    RingedSpace.NaiveCotangent.Tower.source g'.toShHom f.toShHom ⟶
      RingedSpace.NaiveCotangent.Tower.middle f'.toShHom :=
  let shSq :=
    (sq.map (_root_.AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace) :
        CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)
  (RingedSpace.Hom.StructureSheaf.compIso g'.toShHom f.toShHom).hom ≫
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : X'.toSheafedSpace ⟶ Y.toSheafedSpace ↦ k.hom.base)
        shSq.w)).hom.app Y.sheaf ≫
    (RingedSpace.Hom.StructureSheaf.compIso f'.toShHom g.toShHom).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} f'.base).map
      (RingedSpace.Hom.inverseImageStructureSheafHomComm g.toShHom)

end NaiveCotangent.BaseChange
end AlgebraicGeometry.Scheme.Hom
