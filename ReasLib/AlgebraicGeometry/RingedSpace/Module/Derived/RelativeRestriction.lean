/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

@[expose] public section

/-!
# Derived restriction to an inverse-image structure sheaf

This file defines restriction of derived module sheaves from `𝒪_X` to `f⁻¹𝒪_S` for a
morphism of ringed spaces `f : X ⟶ S`.
-/

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite (restrictionAlong)
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom

variable {X S : RingedSpace.{u}}

/-- The source space equipped with the inverse-image structure sheaf `f⁻¹𝒪_S`. -/
abbrev inverseImageBase (f : X ⟶ S) : RingedSpace.{u} :=
  { carrier := X
    presheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).presheaf
    IsSheaf := ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf).2 }

end AlgebraicGeometry.RingedSpace.Hom

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X S : RingedSpace.{u}}

/-- Restriction of `𝒪_X`-modules to modules over the inverse-image sheaf `f⁻¹𝒪_S`. -/
abbrev relativeRestrictionFunctor (f : X ⟶ S) :
    X.Modules ⥤ (RingedSpace.Hom.inverseImageBase f).Modules :=
  restrictionAlong
    (J := Opens.grothendieckTopology X)
    (RingedSpace.Hom.inverseImageStructureSheafHomComm f :
      (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf ⟶ X.sheaf)

end AlgebraicGeometry.RingedSpace.ModuleDerived
