/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Comma.Pseudo
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction

/-!
# Object and `1`-cell action of relative inertia

This leaf owns the map induced by an invertibly commuting pseudo-comma square.
The `2`-cell and local-hom action live in sibling leaves.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia
namespace pseudoComma

noncomputable section

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
