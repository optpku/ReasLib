/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Cokernel
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Generators
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.FiniteFreeExtension

/-!
# Imports for cokernels and adequacy of module-valued functors

This module re-exports the cokernel, generator, and finite-free extension modules.
Together these imports make available change-of-rings exactness, products, and
the definitions of adequacy and linear adequacy.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

end ModuleValuedFunctor.TensorAdequate

namespace ModuleValuedFunctor.Adequate

end ModuleValuedFunctor.Adequate
