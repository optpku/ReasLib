/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections of subobjects of module sheaves

This file owns the sectionwise image submodule attached to a subobject of an
arbitrary sheaf of modules.  It is independent of commutativity, ideal sheaves,
and any geometric realization of the site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.Subobject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{z} R}

/-- The component of a module-sheaf subobject inclusion on an object of the site. -/
noncomputable abbrev inclusionApp
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    (I : SheafOfModules.{z} R).val.obj U ⟶ M.val.obj U :=
  (Hom.val I.arrow).app U

/-- The submodule of `M(U)` consisting of sections coming from the subobject `I`. -/
@[stacks 0GLY "module-subobject section image"]
noncomputable def sections
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    Submodule (R.obj.obj U) (M.val.obj U) :=
  LinearMap.range (inclusionApp I U).hom

end SheafOfModules.Subobject
