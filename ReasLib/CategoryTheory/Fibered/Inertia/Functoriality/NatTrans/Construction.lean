/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of the local `2`-cell action of based inertia

This file owns the component, induced based `2`-morphism, local hom functor, and action on
isomorphisms. Projection computations and whiskering laws are layered separately.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace Inertia

variable {X : BasedCategory.{v₁, u₁} C}
variable {Y : BasedCategory.{v₂, u₂} C}
variable {Z : BasedCategory.{v₃, u₃} C}
variable {F G H : X ⥤ᵇ Y}

namespace map₂

end map₂

namespace map₂

end map₂

end Inertia

end BasedCategory
end CategoryTheory
