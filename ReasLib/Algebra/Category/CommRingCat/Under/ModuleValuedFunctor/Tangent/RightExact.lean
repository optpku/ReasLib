/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Exact
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Pullback
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Tangent
public import ReasLib.CategoryTheory.Functor.Exactness.ShortExact

/-!
# Pointwise exactness and tangent tensors

This module re-exports semilinear maps on the tensors `N ⊗[B] F(B)`
together with pointwise short exactness and the module of pairs with
equal images in a pullback. Pointwise short exactness checks injectivity,
exactness, and surjectivity on the components at each algebra. The imports
also expose the general categorical language of short exact sequences.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

namespace TangentRightExact

end TangentRightExact

end ModuleValuedFunctor
