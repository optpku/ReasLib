/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf

/-!
# Sheaves of modules on categories fibred in groupoids

This module reexports the category of sheaves of modules over a sheaf of rings
and the structure sheaf setup for categories fibred in groupoids over
`(Sch/S)_fppf`. The structure sheaf in this setup is inherited from the big fppf
site by precomposition with the projection.
-/

@[expose] public section

universe u z

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
