/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sequential
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Bottom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
import Mathlib.Tactic.CrossRefAttribute

/-!
# Grothendieck structure on sequential varying-ring modules

@stack 091D

The sheaf-of-modules construction gives the canonical Grothendieck-abelian structure on a
sequential varying-ring module category.  This leaf records the specialization explicitly so
downstream derived-limit declarations can rely on typeclass search without rebuilding a
chapter-local universe pin.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem

/-- Stacks `091D`: a sequential varying-ring module category is abelian. -/
@[stacks 091D "abelian sequential varying-ring module category"]
noncomputable instance moduleSystemAbelian
    (F : SequentialInverseSystem CommRingCat.{u}) :
    Abelian (ModuleSystem.{u, v} F) :=
  SheafOfModules.Bottom.abelian (bottomRingSheaf F)

end CategoryTheory.SequentialInverseSystem

end
