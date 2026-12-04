/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Generators
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Colimits

/-!
# Imports for coreflection of module-valued functors

This module re-exports restriction to finitely presented algebras and the
generator and colimit modules for adequacy. The imports also provide categorical
tools for colimits of a specified shape and for constructing limits from
products and equalizers.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdequate

end ModuleValuedFunctor.TensorAdequate
