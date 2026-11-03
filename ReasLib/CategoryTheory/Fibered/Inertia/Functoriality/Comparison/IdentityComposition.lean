/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Section.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity and composition laws for based inertia

The forgetful-map and identity-section naturality equalities for relative and
absolute inertia, together with strict identity and composition laws for the
underlying `1`-cell action.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' u₃ v₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section Comparison

variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₁' : BasedCategory.{v₁', u₁'} C}
    {S₂ : BasedCategory.{v₂, u₂} C} {S₂' : BasedCategory.{v₂', u₂'} C}

/- Proof strategy: apply `BasedFunctor.ext`; both underlying functors forget the automorphism
and then apply `G`. -/

/- Proof strategy: apply `BasedFunctor.ext`; both functors send an object through `G` and equip
it with the identity automorphism. -/

/- Proof strategy: specialize `RelativeInertia.map.comp_forget` to the structure functors. -/

/- Proof strategy: specialize `RelativeInertia.identitySection.comp_map` to the structure
functors. -/

/- Proof strategy: apply `BasedFunctor.ext` and the identity law for neutral inertia maps. -/

/- Proof strategy: apply `BasedFunctor.ext`; use functoriality of `mapIso` on automorphisms and
proof irrelevance for the base-square witnesses. -/

end Comparison

end BasedCategory
end CategoryTheory
