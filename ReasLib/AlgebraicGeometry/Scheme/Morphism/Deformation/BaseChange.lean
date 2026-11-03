/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation.Action
public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses

/-!
# Base change for infinitesimal deformations of scheme morphisms

For a cartesian change through a thickened base, the conormal comparison determines the
compatible conormal map. The deformation sheaf can then be described using restrictions of
lifts and carries the transported action of the relative differential parameter sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalClosed
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {Z Z' X X' Y Y' : Scheme.{u}}
variable {j : Y ⟶ Y'}

end AlgebraicGeometry.Scheme.Hom.Deformation
