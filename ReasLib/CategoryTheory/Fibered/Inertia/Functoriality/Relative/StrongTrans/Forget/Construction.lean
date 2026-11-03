/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Pseudofunctor.Construction
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of the pseudo-comma relative-inertia forgetful transformation

In a universe stable under relative inertia, the forgetful based functors assemble into a
strong transformation from pseudo-comma relative inertia to the left-endpoint pseudofunctor.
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

namespace forget.naturalityIso

end forget.naturalityIso

namespace forget.Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end forget.Implementation

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
