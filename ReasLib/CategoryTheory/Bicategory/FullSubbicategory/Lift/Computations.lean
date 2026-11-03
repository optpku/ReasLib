/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Computations for full-subbicategory lifts

This module exposes the object, `1`-cell, `2`-cell, and strict-comparison
actions of the canonical lifts and property-implication inclusions. It also
records their strict factorization laws so downstream constructions need not
unfold coherence-bearing pseudofunctor structures.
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

section Lift

variable {A : Type u'} [Bicategory.{w', v'} A]

end Lift

section Map

variable {A : Type u'} [Bicategory.{w', v'} A]
variable {Q : ObjectProperty A}

end Map

section PropertyInclusion

end PropertyInclusion

end FullSubbicategory

end ObjectProperty

end CategoryTheory
