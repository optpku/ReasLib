/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Abelian
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension

/-!
# Imports for tensor extension and adequacy

This module re-exports the adequacy predicates and restriction of
module-valued functors to finitely presented algebras. It also gathers the
tensor-extension and abelian-category imports and the categorical notion
of an additive functor.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdeq

end ModuleValuedFunctor.TensorAdeq
