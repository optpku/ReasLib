/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map

/-!
# Chap04 4.34.2.3

This file is the source-facing recall for the two functorial clauses of Definition 4.34.2. The
computation, naturality, and typed-specialization inventory belongs to the ReasLib owner files and
their routing documentation, not to this numbered entry.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂'

namespace CategoryTheory
namespace BasedCategory

open BasedFunctor

variable {C : Type u} [Category.{v} C]
variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₁' : BasedCategory.{v₁', u₁'} C}
    {S₂ : BasedCategory.{v₂, u₂} C} {S₂' : BasedCategory.{v₂', u₂'} C}

/- 4.34.2.3 (1): an invertibly commuting square in `Cat/C` induces a map on relative
inertia. -/

/- 4.34.2.3 (2): a morphism in `Cat/C` induces a map on absolute inertia. -/

end BasedCategory
end CategoryTheory
