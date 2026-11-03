/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.TwoFibreProduct.Isomorphism.Collapse.Equivalence
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Equivalence.QuasiInverse

/-!
# The presheaf comparison induced by collapse

This leaf identifies the lifted isomorphism presheaf with fibrewise isomorphism classes in the
literal two-fibre-product source.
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
namespace sourcePresheafIso

namespace ofQuasiInverse.hom

end ofQuasiInverse.hom

namespace ofQuasiInverse.inv

end ofQuasiInverse.inv
end sourcePresheafIso

namespace sourcePresheafIso

namespace hom

end hom

namespace inv

end inv
end sourcePresheafIso
end collapse
end FiberedCategoryOver.TwoFibreProduct.Isomorphism
end CategoryTheory
