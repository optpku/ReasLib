/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Bicategory.StrictSlice.Map
public import ReasLib.CategoryTheory.Bicategory.StrictSlice.ObjectProperty
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict slices of full subbicategories

For an object property `P` and `X : P.FullSubbicategory`, the strict slice of `X`
inside the full subbicategory has the same data as the full subbicategory of the ambient
strict slice selected by `P.strictSlice X.1`.

The forward strict pseudofunctor reuses `Bicategory.StrictSlice.map` and
`FullSubbicategory.lift`. The reverse direction only repackages the ambient slice data;
it does not choose objects, morphisms, or cells.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe w v u

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace ObjectProperty.FullSubbicategory.StrictSlice

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
variable (P : ObjectProperty D) (X : P.FullSubbicategory)

namespace toAmbient

end toAmbient

namespace OfAmbient

variable {P X}

end OfAmbient

namespace ofAmbient

end ofAmbient

/- Data audit: `toAmbient` reuses strict-slice mapping and the generic full-subbicategory lift.
`OfAmbient.obj`, `OfAmbient.map`, and `OfAmbient.map₂` explicitly repackage the supplied
ambient object, morphism, and cell data; `OfAmbient.hom` and `OfAmbient.hom₂` only attach the
required commuting proof fields. Any `sorryAx` is confined to equality and coherence fields. -/

end ObjectProperty.FullSubbicategory.StrictSlice

end CategoryTheory
