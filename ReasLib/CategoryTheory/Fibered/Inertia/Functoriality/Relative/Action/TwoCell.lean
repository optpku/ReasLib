/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.Objects

/-!
# `2`-cell action of relative inertia

This leaf owns components, naturality, verticality, and vertical-composition laws for the action
of pseudo-comma `2`-morphisms. The local hom functor is assembled separately.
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

namespace map₂

namespace implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end implementation

namespace component

end component

end map₂

namespace map₂

end map₂

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
