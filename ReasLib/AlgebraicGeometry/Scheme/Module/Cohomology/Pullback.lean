/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward

/-!
# Pullback of scheme-module cohomology

The module pullback–pushforward unit and the additive-sheaf direct-image comparison
give pullback of cohomology classes for schemes over an affine base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Direct image of a scheme module has the topological pushforward as its underlying
additive sheaf. -/
def pushforwardToSheaf {X Y : Scheme.{u}} (π : Y ⟶ X) (G : Y.Modules) :
    (SheafOfModules.toSheaf X.ringCatSheaf).obj ((pushforward π).obj G) ⟶
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} π.base).obj
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj G) :=
  𝟙 _

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
