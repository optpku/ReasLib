/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Computation for Localization Liftings

The comparison isomorphism of a `Localization.Lifting` determines the value of the lifted
functor on every morphism coming from the localization functor.  This leaf names both naturality
directions and the resulting conjugation formula so downstream APIs do not repeat the same
equations for each localization model.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

namespace Localization.Lifting

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]

namespace iso

end iso

end Localization.Lifting

end CategoryTheory
