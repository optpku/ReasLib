/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.CategoryTheory.Sites.Point.Basic

/-!
# Finite locally constant sheaves and points of a site

This module brings together points of a Grothendieck site and finite locally constant
sheaves. The latter are described by local constant models with finite values for sets
and groups, and by finite-type models for modules.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf.IsFiniteLocallyConstant

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type w)]
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
variable {F : Sheaf J (Type w)}

end CategoryTheory.Sheaf.IsFiniteLocallyConstant
