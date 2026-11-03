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

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

namespace TangentRightExact

end TangentRightExact

end ModuleValuedFunctor
