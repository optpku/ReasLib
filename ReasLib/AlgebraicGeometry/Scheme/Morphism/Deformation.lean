/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Restricting local deformations of scheme morphisms

Given a candidate lift from an open subscheme of a thickened source to a thickened
target, `restrictHom` restricts the map to a smaller open by precomposing with
the open immersion. These restrictions are used to compare local lifts on overlaps.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y Y' : Scheme.{u}}

/-- Restrict a candidate local deformation along an inclusion of opens. -/
def restrictHom {U' V' : X'.Opens} (h : V' ≤ U') (a' : U'.toScheme ⟶ Y') :
    V'.toScheme ⟶ Y' :=
  X'.homOfLE h ≫ a'

end AlgebraicGeometry.Scheme.Hom.Deformation
