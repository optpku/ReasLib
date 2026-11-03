/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit

/-!
# Derived colimits over a point

This leaf specializes the generic derived-colimit API to presheaf categories.
It owns the reusable notation and explicit functors for the projection from
`Cᵒᵖ ⥤ A` to a point.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open scoped CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory

/- Lean surface notation for the recurring derived lower shriek `Lπ!` attached to the projection
from a category over a point. -/

end CategoryTheory
