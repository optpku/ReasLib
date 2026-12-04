/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Category

/-!
# Change of rings and cokernels

This module re-exports the definition of module-valued functor morphisms and
Mathlib's exactness results for change of rings. Restriction of scalars preserves
finite colimits, including cokernels, so a cokernel of linear maps over the
target ring remains a cokernel over the source ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}}

end ModuleValuedFunctor
