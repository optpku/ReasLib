/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Coproducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections of module sheaves over quasi-compact site objects

This file lifts the coproduct-preservation theorem for set-valued sheaf sections to module-valued
sections.  The module-valued functor is the reusable owner; forgetting scalars recovers the
abelian-group-valued formulation used in the Stacks Project.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe r w v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Evaluation

end Evaluation

end SheafOfModules

namespace CategoryTheory.Coverage.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {K : Coverage C} {W : C}

end CategoryTheory.Coverage.QuasiCompactObject
