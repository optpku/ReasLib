/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of associated module sheaves

The stalk comparison is the adjoint transpose of the composite from a module into the global
sections of its associated sheaf and then to the stalk. Its invertibility is packaged as a natural
isomorphism in the input module.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

/-- Extend an `R`-module to the local ring at `x` through the map from global scalars. -/
@[stacks 01BH "extension of scalars to an associated-sheaf stalk"]
noncomputable abbrev stalkExtensionFunctor
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  ModuleCat.extendScalars (X.globalSectionsToStalk alpha x)

end AlgebraicGeometry.RingedSpace.Module.Associated
