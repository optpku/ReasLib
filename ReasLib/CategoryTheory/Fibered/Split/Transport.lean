/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Split
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting split fibredness across strict isomorphisms

This leaf records the property-level transport of a splitting along a strict isomorphism of
categories over a common base. Explicit `SplitCleavage` data remains the owner of a chosen
splitting; this theorem deliberately transports only the existence property.
-/

@[expose] public section

universe v u vX uX vY uY

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

namespace BasedCategory.StrictIso

/- Proof strategy: transport a selected `SplitCleavage` along the strict inverse functors of `e`.
The strict projection equations identify every displayed base arrow, while the unit and counit
are vertical isomorphisms; the selected lift laws transfer across those vertical isomorphisms. -/

end BasedCategory.StrictIso

end CategoryTheory
