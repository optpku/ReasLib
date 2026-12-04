/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Module.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Crystal

/-!
# Interfaces for quasi-coherent crystalline modules

This module reexports the restriction interface for crystalline module sheaves
and the site-level predicates for crystals in quasi-coherent and finite locally
free modules.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf SheafOfModules

@[expose] public section

universe u

end
