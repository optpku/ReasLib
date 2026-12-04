/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension
public import ReasLib.Algebra.Category.ModuleCat.FilteredColimitExtension.Additive
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation.Coherent
public import ReasLib.RingTheory.Coherent.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Filtered-colimit extensions over coherent rings

This module re-exports restriction to finitely presented modules, the definitions of
coherent modules and rings, and the APIs for additive functors, exact functors, and kernel
preservation. In particular, coherence of a ring requires each of its finitely generated
ideals to be finitely presented as a module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v w z

namespace ModuleCat

end ModuleCat
