/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso

/-!
# Universe-polymorphic whiskering for based natural isomorphisms

The bicategory-level whiskering operations require all based categories to inhabit one fixed
universe.  This file exposes the underlying based-functor operations directly, so the source,
intermediate, and target total categories may live in independent universes.
-/

@[expose] public section

namespace CategoryTheory

open BasedFunctor

universe u v uX vX uY vY uZ vZ

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

namespace BasedNatIso

end BasedNatIso

end CategoryTheory
