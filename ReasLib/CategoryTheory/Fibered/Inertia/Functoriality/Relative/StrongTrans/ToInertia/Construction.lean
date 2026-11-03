/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.ToInertia.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative-to-absolute inertia as a strong transformation

The relative-to-absolute comparison is naturally universe-changing.  Its target first takes
the left endpoint of a pseudo-comma arrow and then applies absolute inertia, so no
universe-stability hypothesis is needed.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace RelativeInertia
namespace pseudoComma

namespace toInertiaStrong

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end toInertiaStrong

end pseudoComma
end RelativeInertia

end

end BasedCategory
end CategoryTheory
