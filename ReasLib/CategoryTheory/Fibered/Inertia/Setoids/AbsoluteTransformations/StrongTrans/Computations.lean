/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.AbsoluteTransformations.StrongTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.Forget.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.StrongTrans.IdentitySection.Computations

/-!
# Strong transformation computations for setoid-fibred inertia

Component, naturality, equivalence, and inverse-transformation readouts.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Setoids

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace Inertia

namespace forget.strongTrans

end forget.strongTrans

namespace forget.pointwiseEquivalence

end forget.pointwiseEquivalence

namespace forget.pseudofunctorEquivalence

end forget.pseudofunctorEquivalence

namespace identitySection.strongTrans

end identitySection.strongTrans

end Inertia

end FiberedCategoryOver.Setoids

end CategoryTheory
