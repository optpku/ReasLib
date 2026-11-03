/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Relative.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.Construction

/-!
# Local action of fibred relative inertia

This file owns the reusable `1`- and `2`-morphism data of relative inertia on
the pseudo-comma bicategory.  The corresponding readout and functoriality
lemmas are in `Relative.Action.Computations`.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open Bicategory
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace map₂

namespace implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end implementation

namespace implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end implementation

end map₂

namespace map₂

end map₂

/-!
The construction above is intentionally split at the based layer: `map₂.basedNatTrans` owns the
concrete components, while `map₂` only restores the fibred hom-property witness.
-/

end

end FiberedCategoryOver.RelativeInertia.pseudoComma
end CategoryTheory
