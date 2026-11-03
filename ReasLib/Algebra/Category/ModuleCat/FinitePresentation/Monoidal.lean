/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Monoidal.Universe
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Module.FinitePresentation.TensorProduct

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty

universe uR uM

namespace ModuleCat

variable (R : Type uR) [CommRing R]

namespace isFinitePresentation

end isFinitePresentation

end ModuleCat
