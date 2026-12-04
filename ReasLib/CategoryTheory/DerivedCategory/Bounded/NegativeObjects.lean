/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.EnoughNegativeObjects
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.TopCohomology

/-!
# Enough negative objects and bounded derived categories

This module re-exports `HasEnoughNegativeObjects`, the condition that every object
`M` of an abelian category admits an epimorphism `N ⟶ M` with every map
`M ⟶ N` equal to zero. It also re-exports the bounded derived category modules
on cohomology for the single-object functor.
-/

@[expose] public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded

end CategoryTheory.DerivedCategory.Bounded
