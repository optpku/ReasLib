/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Abelian
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Injectives
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization

/-!
# Derived functor tools for adequacy

This module re-exports the imports for working with injectives and coreflections
in the setting of adequate functors. They provide additive adjunctions and
vanishing predicates for positive degrees of ordinary and bounded-below right
derived functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor.RightDerived CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

end ModuleValuedFunctor.TensorAdequate
