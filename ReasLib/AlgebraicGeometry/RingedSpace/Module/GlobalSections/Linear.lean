/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Center.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linearity over global sections

The ring of global sections of a ringed space acts canonically on its category of module sheaves.
The action is constructed through the categorical center, so scalar notation is available without
rebuilding local instances in downstream files.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GlobalSections

variable {X : RingedSpace.{u}}

/-- Restriction of global functions to an open subset. -/
abbrev restrict (X : RingedSpace.{u}) (U : Opens X.carrier) :
    globalSectionsRing X ⟶ sectionsRingOnOpen X U :=
  X.presheaf.map (Opens.leTop U).op

/-- Multiplication by a global function on the sections of a module sheaf over one open. -/
noncomputable abbrev mulApp
    (f : globalSectionsRing X) (M : X.Modules) (U : (Opens X.carrier)ᵒᵖ) :
    M.val.obj U ⟶ M.val.obj U :=
  letI : Module (X.presheaf.obj U) (M.val.obj U) := (M.val.obj U).isModule
  ModuleCat.ofHom
    (LinearMap.lsmul (X.presheaf.obj U) (M.val.obj U)
      ((restrict X U.unop).hom f))

end AlgebraicGeometry.RingedSpace.GlobalSections

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace
