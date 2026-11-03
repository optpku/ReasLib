/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Biterminal
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Pith.Biterminal
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Fibered.Closure
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Bilimit

/-!
# Two-fibre-product cones in the pith of fibred categories

The generic locally induced cone descends to the pith of fibred categories, retaining only
invertible vertical `2`-morphisms.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct
namespace Pith

variable {X Y S : Bicategory.Pith
  (FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C)}

namespace cone

/- Proof strategy: apply `PseudoPullbackCone.isBiterminal_of_isBilimit`; the full cone is a
bilimit by `LocallyInduced.TwoFibreProduct.cone.isBilimit`, and
`PseudoPullbackCone.toPith.isBilimit` restricts its comparison equivalences to the pith. -/

end cone

end Pith
end TwoFibreProduct
end LocallyInduced

end CategoryTheory
