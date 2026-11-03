/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Computations for full-subbicategory pseudofunctor lifts

This module exposes the object, `1`-cell, `2`-cell, comparison, and
factorization computations of the canonical arbitrary pseudofunctor lift.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v'

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

variable {P : ObjectProperty D}

section PseudofunctorLift

variable {A : Type u'} [Bicategory.{w', v'} A]

end PseudofunctorLift

end FullSubbicategory

end ObjectProperty

end CategoryTheory
