/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.ObjectProperty.Congruence

/-!
# Postcomposition transport for locally induced two-fibre-product object properties

These lemmas reflect isomorphisms after postcomposition by a bicategorical equivalence before
transporting an equivalence-closed property of the apex.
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

/- Proof strategy: use `Bicategory.postcomp_isEquivalence` and
`Functor.FullyFaithful.preimageIso` to reflect `α` and `β`, then apply
`congr_iff`. -/

/- Proof strategy: specialize `congrPostcomp_iff` with `α` and the identity
isomorphism of `G ≫ e.hom`. -/

/- Proof strategy: specialize `congrPostcomp_iff` with the identity isomorphism
of `F ≫ e.hom` and `β`. -/

end ObjectProperty

end TwoFibreProduct
end LocallyInduced

end CategoryTheory
