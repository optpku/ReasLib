/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Underlying

/-!
# Restricted module-valued functors and tensor extension imports

This module re-exports the category of module-valued functors on finitely
presented `A`-algebras, alongside the module-valued functor and scalar-change
interfaces imported by `Underlying` and `TensorExtension`. Morphisms of
restricted functors are families of linear maps commuting with the semilinear
transition maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor

end ModuleValuedFunctor
