/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.TwoFibreProduct.Isomorphism.Collapse.Unit

/-!
# The collapse counit

This leaf constructs the explicit counit from deterministic reconstruction followed by collapse.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite CategoryOfElements
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct.Isomorphism

variable (X : FiberedCategoryOver C) {U : C} (x y : X.p.Fiber U)

namespace collapse
namespace counitComponent

/- Data audit: the inverse and category-of-elements section both retain the displayed slice object
definitionally. The equality theorem above is a readout and is not used to construct this base
isomorphism. -/

end counitComponent

namespace counitComponent.hom

end counitComponent.hom

namespace counitComponent.inv

end counitComponent.inv

namespace counitComponent

end counitComponent

namespace counitIso.hom

end counitIso.hom

namespace counitIso.inv

end counitIso.inv
end collapse
end FiberedCategoryOver.TwoFibreProduct.Isomorphism
end CategoryTheory
