/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Underlying abelian sheaves of module sheaves

For a fixed ring `R`, `moduleSheafToAddCommGrp` sends a sheaf of `R`-modules on a
Grothendieck site to its underlying sheaf of abelian groups. The construction uses
the fact that postcomposition with the forgetful functor preserves the sheaf
condition. On underlying presheaves, it is given by that same postcomposition.
-/

@[expose] public section

universe v u r w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (R : Type r) [Ring R]

/-- The functor taking a sheaf of modules to its underlying sheaf of abelian groups.
The optional preservation proof is synthesized after the module universe is inferred. -/
def moduleSheafToAddCommGrp
    (h : J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) := by infer_instance) :
    Sheaf J (ModuleCat.{w} R) ⥤ Sheaf J AddCommGrpCat.{w} :=
  letI := h
  sheafCompose J (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})

/-- The presheaf underlying the abelian sheaf of a module sheaf is obtained by
composition with the forgetful functor. -/
theorem moduleSheafToAddCommGrp_obj_obj
    [J.HasSheafCompose (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})]
    (P : Sheaf J (ModuleCat.{w} R)) :
    ((moduleSheafToAddCommGrp J R).obj P).obj =
      P.obj ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} := rfl

end CategoryTheory
