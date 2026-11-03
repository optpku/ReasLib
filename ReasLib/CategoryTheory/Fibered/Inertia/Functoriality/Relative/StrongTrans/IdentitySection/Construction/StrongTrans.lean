/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.StrongTrans.IdentitySection.Construction.Component
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import Mathlib.Tactic.CrossRefAttribute

/-!
# Strong-transformation coherence for the pseudo-comma identity section

The component and naturality data are public and owned by `Construction.Component`.  This leaf
keeps the `StrongTrans` coherence witnesses private while exporting the bundled transformation.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory
namespace BasedCategory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace RelativeInertia
namespace pseudoComma

namespace identitySection.Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end identitySection.Implementation

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
