/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Pseudofunctor.Projections

/-!
# Equivalence transport for object properties of locally induced two-fibre products

These are the primary transport lemmas: first for equivalences of bundled cospans, then for
componentwise equivalent cospans.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open BasedCategory ObjectProperty
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace LocallyInduced
namespace TwoFibreProduct

variable {P : ObjectProperty (BasedCategory.{max v vB, max w (max u (max v vB))} C)}
variable {Q : Bicategory.HomProperty (fun X : P.FullSubbicategory ↦ X.1)}
variable [Q.IsMultiplicative]

variable [isoClosed : Q.IsClosedUnderIsomorphisms]

namespace ObjectProperty

/- Proof strategy: apply `ObjectProperty.prop_iff_of_equivalence R` to
`pseudofunctor.mapEquivalence e`. -/

/- Proof strategy: construct the bundled cospan equivalence with
`Bicategory.Cospan.equivalenceMk eX eY eS α β`, then apply
`cospanEquivalence_iff`. -/

end ObjectProperty

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
