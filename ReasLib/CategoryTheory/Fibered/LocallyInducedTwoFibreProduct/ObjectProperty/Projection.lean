/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Equivalence.ObjectProperty
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Bilimit

/-!
# Projection-pasting transport for locally induced two-fibre-product object properties

These are the reassociation-facing property transport lemmas for iterated locally induced
two-fibre products.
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

/- Proof strategy: paste the canonical bilimit cones for the two iterated pseudopullbacks,
compare their apices by bilimit uniqueness, and transport `R` across the resulting
equivalence. -/

/- Proof strategy: derive this from `leftProjection_iff` by swapping the inner
and outer cospans, or use the symmetric bilimit-pasting argument. -/

end ObjectProperty

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
