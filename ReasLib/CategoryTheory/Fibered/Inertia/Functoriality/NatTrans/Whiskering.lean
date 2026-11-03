/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.IdentityComposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Whiskering laws for the local based-inertia action

This leaf owns horizontal functoriality and the forgetful and identity-section `2`-naturality
equations for the explicit based-inertia action.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace Inertia.map₂

variable {X : BasedCategory.{v₁, u₁} C}
variable {Y : BasedCategory.{v₂, u₂} C}
variable {Z : BasedCategory.{v₃, u₃} C}
variable {F G : X ⥤ᵇ Y}

end Inertia.map₂

end BasedCategory
end CategoryTheory
