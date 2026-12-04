/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.AddCommGrp.Monoidal
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import Mathlib.CategoryTheory.Sites.Monoidal
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Tensor products of abelian sheaves

This module re-exports the monoidal structure on abelian groups given by tensor
product over the integers, together with the monoidal machinery for sheaves on a
site. It also brings together the constant integer sheaf and the abelian category
structures on abelian groups and abelian sheaves. Morphisms from the constant
integer sheaf identify with global sections.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J AddCommGrpCat.{w}]

end CategoryTheory.Sheaf
