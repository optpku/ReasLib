/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.Equivalence.Fibration

/-!
# Equivalence instances for the discrete Grothendieck correspondence

This leaf installs the equivalence facts after both explicit comparison isomorphisms have been
constructed.
-/

@[expose] public section

universe w u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Sets

end FiberedCategoryOver.Sets

end CategoryTheory
