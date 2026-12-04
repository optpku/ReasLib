/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension

/-!
# Imports for underlying functors of module-valued functors

This module re-exports the categorical and tensor-extension imports for
module-valued functors on commutative algebras. They provide the setting for
viewing the values and transitions in a fixed target category.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v

namespace ModuleValuedFunctor

end ModuleValuedFunctor
