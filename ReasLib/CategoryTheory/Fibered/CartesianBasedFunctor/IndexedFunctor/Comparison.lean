/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.IndexedFunctor.Basic

/-!
# Indexed comparison of cleavages

The identity cartesian based functor gives the canonical indexed comparison
between the pseudofunctors associated to two cleavages of one projection.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor Opposite
open scoped CategoryTheory.Bicategory

namespace Functor.Cleavage

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S] {p : S ⥤ C}

end Functor.Cleavage

end CategoryTheory
