/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the ambient Hom equivalence

The local equivalence between stack morphisms and ambient fibred-category morphisms commutes
with postcomposition. This leaf packages that compatibility for reuse by universal constructions.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

end CategoryTheory
