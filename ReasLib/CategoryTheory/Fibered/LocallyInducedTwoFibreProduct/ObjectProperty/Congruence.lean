/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.ObjectProperty.Equivalence

/-!
# Congruence API for object properties of locally induced two-fibre products

The apex is invariant, for every equivalence-closed object property, under replacing either or
both cospan legs by isomorphic morphisms.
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

/- Proof strategy: specialize `congrCospan_iff` to identity equivalences at all
three vertices and the symmetries of `α` and `β`, inserting the canonical unitors. -/

/- Proof strategy: specialize `congr_iff` with `α` and the identity isomorphism
of `G`. -/

/- Proof strategy: specialize `congr_iff` with the identity isomorphism of `F`
and `β`. -/

end ObjectProperty

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
