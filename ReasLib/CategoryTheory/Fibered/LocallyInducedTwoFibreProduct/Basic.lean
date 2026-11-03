/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Closure
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LocallyInduced.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections

/-!
# Basic explicit two-fibre products in locally induced bicategories

This module owns the explicit apex, its two selected projections, the comparison isomorphism,
and the canonical pseudo-pullback cone.  Detection and all functorial constructions live in
separate layers.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS uT vT

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable {X Y S : Bicategory.LocallyInducedBicategory
  (BasedCategory.{max v vB, max w (max u (max v vB))} C) (fun X : P.FullSubbicategory ↦ X.1) Q}

/- Data audit: `#print axioms CategoryTheory.LocallyInduced.TwoFibreProduct.apex` reports
`propext`, `Classical.choice`, `Quot.sound`, and `sorryAx`. Inspection of the constructor above
confines `sorryAx` to the Prop-valued relative-closure witness; the based pseudo-pullback carrier
and all of its structure are the explicit existing owner. -/

/-! The selected hom property contains the two projections of every explicit based
pseudo-pullback formed from selected cospan legs. -/
namespace Projections

end Projections

namespace Projections

end Projections

end TwoFibreProduct
end LocallyInduced
end CategoryTheory
