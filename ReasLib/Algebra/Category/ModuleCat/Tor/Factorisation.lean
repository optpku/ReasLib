/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Tor and finite presentations of modules

This module re-exports the abelian and tensor product structures on the category
of modules, along with projective modules and finite presentations. It also
re-exports `Tor` and `Tor'`, obtained by left-deriving the tensor product in the
second and first variables, respectively.
-/

@[expose] public section

open CategoryTheory

universe u

namespace LinearMap

end LinearMap
