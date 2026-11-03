/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Square.Routes.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison in the relative-inertia square

This module owns the objectwise and based natural isomorphisms comparing the
target and source routes. Their component readouts live in `Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory

open BasedNatIso BasedNatTrans
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}

namespace RelativeInertia

namespace Square

/- Proof strategy: unfold the two routes and use `Z.mapAut_hom.symm`. -/

/- Proof strategy: apply `RelativeInertia.hom_ext`; both underlying arrows reduce to the image
under `F` of the underlying arrow of `f`. -/

/- Proof strategy: unfold `comparisonIso.app`; its underlying arrow is the identity and the two
routes have the same base projection. -/

end Square

end RelativeInertia

end BasedCategory
end CategoryTheory
