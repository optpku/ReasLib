/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Comparison cells for full-subbicategory lifts

This leaf records the identity and composition comparison cells of the two
specialized strict lifts.  The statements use the ambient `2`-cells directly,
so downstream code does not need to unfold `map` or `ιOfLE` into `lift`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v'

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

variable {P : ObjectProperty D}

section Map

variable {A : Type u'} [Bicategory.{w', v'} A]
variable {Q : ObjectProperty A}

end Map

section PropertyInclusion

end PropertyInclusion

end FullSubbicategory

end ObjectProperty

end CategoryTheory
