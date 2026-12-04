/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor

/-!
# Categorical imports for module-valued functors

This module re-exports module-valued functors and their morphisms, together
with the categorical theory of kernels and injective objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

end ModuleValuedFunctor
