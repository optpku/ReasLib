/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lazard's theorem for bundled modules

This leaf identifies flat bundled modules with the ind-completion of the
finite-free object property.

@stack 058G
-/

@[expose] public section

open CategoryTheory

universe u

namespace CategoryTheory.ModuleCat

variable {R : Type u} [CommRing R]

end CategoryTheory.ModuleCat
