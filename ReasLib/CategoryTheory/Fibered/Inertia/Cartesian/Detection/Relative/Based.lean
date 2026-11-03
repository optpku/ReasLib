/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Relative.Underlying

/-!
# Based cartesian closure for relative inertia

This leaf owns the preservation statements for based forgetful, identity-section, square-map,
and relative-to-absolute actions. Their generic detection criteria are in `Underlying`.
-/

@[expose] public section

universe u v uS vS uT vT w
universe u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂'

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace BasedCategory.RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vS, uS} C}
variable {Y : BasedCategory.{vT, uT} C}

namespace Detection.StronglyCartesian

end Detection.StronglyCartesian

end BasedCategory.RelativeInertia

end CategoryTheory
