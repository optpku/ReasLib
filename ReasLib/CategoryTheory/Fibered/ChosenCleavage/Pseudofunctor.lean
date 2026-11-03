/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Computations

/-!
# Choice-specialized fiber pseudofunctors

The reusable construction of a fiber pseudofunctor is
`Functor.Cleavage.toPseudofunctor`, which keeps the cleavage explicit.  This module is the
separate application boundary for contexts where a projection is only known to be fibred and a
cleavage is selected with `Functor.Cleavage.ofIsFibered`.

Keeping this specialization in its own module makes the noncanonical choice visible in the import
graph while retaining a convenient API for applications that do not compare arbitrary cleavages.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor

end Functor

end CategoryTheory
