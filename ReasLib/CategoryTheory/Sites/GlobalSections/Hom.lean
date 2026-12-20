/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Global sections as morphisms from the constant integer sheaf -/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{w}]

/-- The additive Hom functor represented by the constant integer sheaf. -/
abbrev globalSectionsHomFunctor :
    Sheaf J AddCommGrpCat.{w} ⥤ AddCommGrpCat.{max u w} :=
  preadditiveCoyoneda.obj (op (constantIntegerSheaf J))

end CategoryTheory.Sheaf
