/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of relative-to-absolute inertia naturality

This leaf owns the canonical based natural isomorphism comparing relative-inertia mapping with
passage to absolute inertia.  Objectwise and component readouts are layered separately.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]
variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₁' : BasedCategory.{v₁', u₁'} C}
    {S₂ : BasedCategory.{v₂, u₂} C} {S₂' : BasedCategory.{v₂', u₂'} C}
    {F₁ : S₁ ⥤ᵇ S₁'} {F₂ : S₂ ⥤ᵇ S₂'}

namespace RelativeInertia.toInertia

namespace Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Implementation

namespace naturalityIso

end naturalityIso

namespace naturalityIso

end naturalityIso

end RelativeInertia.toInertia

end BasedCategory
end CategoryTheory
