/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Abelian
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension

/-!
# Ext tools for adequate functors

This module re-exports the computation of `Ext` by injective resolutions in
Mathlib, together with the module-valued functor interfaces and the adequacy
predicates. Adequacy expresses a presentation as a kernel, and linear adequacy
requires the presenting modules to be finite free.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor

end ModuleValuedFunctor
