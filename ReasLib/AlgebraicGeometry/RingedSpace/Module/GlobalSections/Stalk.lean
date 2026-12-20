/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction

/-!
# Germs of global sections of module sheaves

This file owns the canonical map from global sections to a stalk and its module-valued analogue.
The latter is packaged both objectwise and as a natural transformation after restriction of
scalars.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

/-- The ring map from global scalars to the stalk at `x`, after a chosen map into global
sections. -/
@[stacks 01BH "global sections to stalk"]
noncomputable abbrev globalSectionsToStalk
    (alpha : R →+* X.globalSectionsRing) (x : X) :
    R →+* X.presheaf.stalk x :=
  (X.presheaf.Γgerm x).hom.comp alpha

end AlgebraicGeometry.RingedSpace
