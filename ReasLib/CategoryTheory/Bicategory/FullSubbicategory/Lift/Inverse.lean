/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Bicategory.StrictPseudofunctor.Inverse

/-!
# Strict inverses restricted to full subbicategories

This module transports equality-level inverse certificates through the canonical
`FullSubbicategory.map` construction.  It is the shared owner for restricting mutually inverse
strict pseudofunctors to object properties preserved in both directions.
-/

@[expose] public section

universe wA vA uA wD vD uD

namespace CategoryTheory.ObjectProperty.FullSubbicategory

open CategoryTheory.Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {Q : ObjectProperty A} {P : ObjectProperty D}

end CategoryTheory.ObjectProperty.FullSubbicategory
