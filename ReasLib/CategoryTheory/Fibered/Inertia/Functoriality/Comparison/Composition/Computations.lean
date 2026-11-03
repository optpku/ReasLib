/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparison computations for based inertia

This leaf exposes the underlying-arrow and component projections of the
canonical composition comparison.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v u₁ v₁ v₂ u₂ v₃ u₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]
variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₂ : BasedCategory.{v₂, u₂} C}

namespace Inertia
namespace mapCompIso

end mapCompIso

end Inertia
end BasedCategory
end CategoryTheory
