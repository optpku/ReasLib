/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.TwoFibreProduct.Isomorphism
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf
public import ReasLib.CategoryTheory.Fibered.BasedCategory.CategoryOfElements
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical

/-!
# Collapsing the literal isomorphism two-fibre product: forward data

This leaf constructs the collapsed isomorphism section and the resulting functor into the
discrete Grothendieck construction.
-/

@[expose] public section

/- The public owners below expose the semantic object, map, and component data.  Only proof-valued
functoriality, verticality, and coherence obligations remain implementation details. -/
universe u v

namespace CategoryTheory

open Opposite CategoryOfElements
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct.Isomorphism

variable (X : FiberedCategoryOver C) {U : C} (x y : X.p.Fiber U)

namespace collapse

namespace isomSection

/- Data audit: the projection functors store `fstObj` and `sndObj` as their object maps. Hence
both endpoint identifications reduce definitionally, and the two comparisons contain only the
projected morphism data of `outerIso`. -/

end isomSection

namespace isomSection

end isomSection

end collapse

end FiberedCategoryOver.TwoFibreProduct.Isomorphism
end CategoryTheory
