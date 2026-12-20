/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module sheaves over a constant ring sheaf

A `ModuleCat R`-valued sheaf has a canonical view as a sheaf of modules over
the constant ring sheaf `R̲`.  This file packages that construction as functors
on presheaves and sheaves, so downstream finiteness and exactness APIs can use
the canonical `SheafOfModules` owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type w} [Ring R]

namespace ConstantModule

/-- The canonical map from the constant ring presheaf with value `R` to the
constant ring sheaf. -/
abbrev ringMap
    [HasWeakSheafify J RingCat.{w}] :
    (Functor.const Cᵒᵖ).obj (RingCat.of R) ⟶
      ((constantSheaf J RingCat.{w}).obj (RingCat.of R)).obj :=
  toSheafify J ((Functor.const Cᵒᵖ).obj (RingCat.of R))

/-- The canonical `R`-module structure on a section of a `ModuleCat R`-valued
sheaf, displayed over the constant ring presheaf. -/
abbrev sectionModule (F : Sheaf J (ModuleCat.{w} R)) (X : Cᵒᵖ) :
    Module (((Functor.const Cᵒᵖ).obj (RingCat.of R)).obj X)
      ((F.obj ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).obj X) :=
  inferInstanceAs (Module R (F.obj.obj X))

/-- The canonical section module is available to typeclass search when a
`ModuleCat R`-valued sheaf is viewed over the constant ring presheaf. -/
instance sectionModule_instance
    (F : Sheaf J (ModuleCat.{w} R)) (X : Cᵒᵖ) :
    Module (((Functor.const Cᵒᵖ).obj (RingCat.of R)).obj X)
      ((F.obj ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).obj X) :=
  sectionModule F X

end ConstantModule

variable [HasWeakSheafify J RingCat.{w}]
variable [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

namespace ConstantModule

end ConstantModule

end CategoryTheory.Sheaf
