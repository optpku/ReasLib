/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative representability criteria for presheaves

Relative representability is stable over a representable codomain.  For a presheaf, relative
representability of the diagonal can be tested either on all sections or on pairwise pullbacks of
representable sections.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

namespace Functor.relativelyRepresentable

section Diagonal

end Diagonal

end Functor.relativelyRepresentable

end CategoryTheory
