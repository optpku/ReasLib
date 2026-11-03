/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Grothendieck Module Categories on Ringed Spaces

`RingedSpace.Modules X` is definitionally a sheaf-of-modules category.  Its
Grothendieck-abelian instance is therefore owned by the generic
`SheafOfModules` leaf.  This module retains named ringed-space bridge theorems.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace

namespace Modules

end Modules

end AlgebraicGeometry.RingedSpace
