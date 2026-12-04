/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# The sheaf condition via coyoneda

This module re-exports the theory of category-valued sheaves on a Grothendieck site.
A presheaf `P` is a sheaf if each type-valued presheaf `Hom(E, P(-))` obtained by
composing with a coyoneda functor is a sheaf. The exports include the equivalent
limit condition for covering sieves and an equalizer criterion under suitable hypotheses.
-/

@[expose] public section

universe uC vC uA vA

namespace CategoryTheory.Presheaf

end CategoryTheory.Presheaf
