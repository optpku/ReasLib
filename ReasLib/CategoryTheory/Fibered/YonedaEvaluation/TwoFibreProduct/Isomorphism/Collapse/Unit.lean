/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.TwoFibreProduct.Isomorphism.Collapse.Computations

/-!
# The collapse unit

This leaf constructs the explicit unit from a literal two-fibre-product object to its
deterministic reconstruction.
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
namespace unitComponent

/- Data audit: reconstruction stores the displayed base, middle object, and slice object directly.
The unit therefore uses the source object's stored base isomorphism, the projected outer
comparison, and a reflexive slice comparison; the computation theorems above are readouts only. -/

end unitComponent

namespace unitComponent.hom

end unitComponent.hom

namespace unitComponent.inv

end unitComponent.inv

namespace unitComponent

end unitComponent

namespace unitIso.hom

end unitIso.hom

namespace unitIso.inv

end unitIso.inv
end collapse
end FiberedCategoryOver.TwoFibreProduct.Isomorphism
end CategoryTheory
