/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Gorenstein.Ring
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Localization
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.FiniteCoextension
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.FlatExtension

/-!
# Gorenstein rings and formal fibers

This module re-exports the formal-fiber conditions for field-algebra properties and the
Gorenstein ring predicate, which tests Gorensteinness at each prime localization of a
Noetherian ring. Its exports also include dualizing complexes over Noetherian rings,
characterized by finite injective dimension, finite cohomology modules, and an invertible
homothety map.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
