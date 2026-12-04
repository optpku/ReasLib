/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension.FiniteCohomology
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Dualizing complexes and finite coextension

This module re-exports dualizing complexes, the derived coextension-of-scalars
setup, and finiteness for modules and algebras. These imports provide the setting
for studying coextension along a ring map whose target is finite as a module
over its source.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsDualizingComplex

end CategoryTheory.DerivedCategory.IsDualizingComplex
