/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization

/-!
# Dualizing complexes and localization away from an element

This module re-exports the localization setup for dualizing complexes, which
brings together the dualizing complex predicate, derived extension of scalars,
and localization of submodules. Localization away from an element uses the
multiplicative set of its powers.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
