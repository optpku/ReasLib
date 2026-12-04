/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy

/-!
# Imports for generators of adequate functors

This module re-exports categorical products and the kernel-presentation
predicates for adequacy. Linear adequacy is the special case in which the
presenting map is between finite free modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

end ModuleValuedFunctor.TensorAdequate
