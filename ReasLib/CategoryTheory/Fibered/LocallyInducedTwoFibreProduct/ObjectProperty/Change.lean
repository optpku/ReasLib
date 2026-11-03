/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.ObjectProperty.Equivalence
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Graph
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Symmetry.Equivalence

/-!
# Change-of-presentation API for locally induced two-fibre products

This layer specializes cospan-equivalence transport to changing an endpoint, the common base,
identity legs, and the ordering of the two legs.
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

namespace ObjectProperty

section CospanEquivalence

variable [isoClosed : Q.IsClosedUnderIsomorphisms]

/- Proof strategy: specialize `congrCospan_iff` to `e`, identity equivalences on
`Y` and `S`, `α`, and the canonical unitor comparison for `G`. -/

/- Proof strategy: specialize `congrCospan_iff` to identity equivalences on `X`
and `S`, `e`, the canonical unitor comparison for `F`, and `β`. -/

/- Proof strategy: specialize `congrCospan_iff` to identity endpoint
equivalences, `e`, and the symmetries of `α` and `β`, inserting the canonical unitors. -/

end CospanEquivalence

/- Proof strategy: transport `R` along `graph.equivalence F`, reversing the orientation of
`ObjectProperty.prop_iff_of_equivalence`. -/

/- Proof strategy: first apply `swap_iff`, then `rightIdentity_iff`. -/

/- Proof strategy: apply `ObjectProperty.prop_iff_of_equivalence R` to
`swap.equivalence F G`. -/

end ObjectProperty

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
