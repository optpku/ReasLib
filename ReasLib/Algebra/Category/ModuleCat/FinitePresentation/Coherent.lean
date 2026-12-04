/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.RingTheory.Coherent.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Finitely presented modules over coherent rings

This module re-exports the finitely presented full subcategory of `ModuleCat`, the
definitions of coherent modules and rings, and the finite-limit API. A coherent module is
finitely generated and each of its finitely generated submodules is finitely presented.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u v

namespace ModuleCat

end ModuleCat
