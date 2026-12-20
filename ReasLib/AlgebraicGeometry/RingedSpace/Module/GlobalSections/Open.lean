/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of global module sections to an open subset

A map from a coefficient ring into global functions induces compatible scalar maps to every open
subset. This leaf packages both the ring maps and restriction of module sections, objectwise and
as a natural transformation.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}} {R : Type u} [CommRing R]

/-- Restrict a chosen global scalar action to an open subset. -/
@[stacks 01BH "global sections to an open"]
noncomputable abbrev globalSectionsToOpen
    (alpha : R →+* X.globalSectionsRing) (U : Opens X) :
    R →+* X.presheaf.obj (op U) :=
  (X.presheaf.map (topOpenRestriction (X := X) (op U))).hom.comp alpha

/-- The value on `U` obtained by restricting a global module section. -/
noncomputable abbrev moduleGlobalSectionsToOpenValue
    (G : X.Modules) (U : Opens X) (m : G.val.obj (op (⊤ : Opens X))) :
    G.val.obj (op U) :=
  G.val.map (topOpenRestriction (X := X) (op U)) m

end AlgebraicGeometry.RingedSpace
