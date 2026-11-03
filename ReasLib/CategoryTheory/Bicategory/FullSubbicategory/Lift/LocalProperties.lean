/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Bicategory.LocalProperties

/-!
# Local equivalences of full-subbicategory inclusions

The inclusion attached to an implication of object properties is locally an
equivalence because it changes only object-membership witnesses.  This module
contains the corresponding hom-category inverse data and instances.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {P : ObjectProperty D}

namespace Implementation

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`; the underlying cell of the
lifted morphism is definitionally `η.hom`. -/

/- Proof strategy: apply `Bicategory.InducedBicategory.hom₂_ext`; both sides expose the
ambient cell `η.hom`. -/

end Implementation

namespace ιOfLE

/- Proof strategy: construct `Functor.IsEquivalence` directly. Fill `faithful` and `full` from
`Implementation.ιOfLEMapFunctorFullyFaithful h X Y`; fill `essSurj` by rebuilding every target
`1`-morphism from
its ambient representative with `Bicategory.InducedBicategory.mkHom`. The equivalence class owns
the three standard derived instances. -/

/- Proof strategy: supply `mapFunctorIsEquivalence h X Y` at every pair of objects. -/

end ιOfLE

end FullSubbicategory

end ObjectProperty

end CategoryTheory
