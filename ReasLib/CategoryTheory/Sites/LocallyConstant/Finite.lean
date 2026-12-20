/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Finite locally constant sheaves

This leaf specializes `Sheaf.IsLocallyConstantWith` to finite sets, finite
groups, finite abelian groups, and finite-type modules.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

section FiniteLocallyConstantTypes

variable [HasWeakSheafify J (Type w)]
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]

/-- A set-valued sheaf is finite locally constant when its local constant models have
finite values. -/
abbrev IsFiniteLocallyConstant (F : Sheaf J (Type w)) : Prop :=
  IsLocallyConstantWith (J := J) Finite F

namespace IsFiniteLocallyConstant

end IsFiniteLocallyConstant

/-- The object property of finite locally constant set-valued sheaves. -/
abbrev finiteLocallyConstant (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)] : ObjectProperty (Sheaf J (Type w)) :=
  fun F ↦ IsFiniteLocallyConstant F

end FiniteLocallyConstantTypes

section FiniteLocallyConstantGroups

variable [HasWeakSheafify J GrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) GrpCat.{w}]

/-- A group-valued sheaf is finite locally constant when its local constant models have
finite group values. -/
abbrev IsFiniteLocallyConstantGrp (F : Sheaf J GrpCat.{w}) : Prop :=
  IsLocallyConstantWith (J := J) (fun A : GrpCat.{w} ↦ Finite A) F

namespace IsFiniteLocallyConstantGrp

end IsFiniteLocallyConstantGrp

/-- The object property of finite locally constant group-valued sheaves. -/
abbrev finiteLocallyConstantGrp (J : GrothendieckTopology C) [HasWeakSheafify J GrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) GrpCat.{w}] : ObjectProperty (Sheaf J GrpCat.{w}) :=
  fun F ↦ IsFiniteLocallyConstantGrp F

end FiniteLocallyConstantGroups

section FiniteLocallyConstantAddCommGroups

variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

/-- A sheaf of abelian groups is finite locally constant when its local constant models have
finite abelian-group values. -/
abbrev IsFiniteLocallyConstantAddCommGrp (F : Sheaf J AddCommGrpCat.{w}) : Prop :=
  IsLocallyConstantWith (J := J) (fun A : AddCommGrpCat.{w} ↦ Finite A) F

namespace IsFiniteLocallyConstantAddCommGrp

end IsFiniteLocallyConstantAddCommGrp

/-- The object property of finite locally constant abelian-group-valued sheaves. -/
abbrev finiteLocallyConstantAddCommGrp (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}] :
    ObjectProperty (Sheaf J AddCommGrpCat.{w}) :=
  fun F ↦ IsFiniteLocallyConstantAddCommGrp F

end FiniteLocallyConstantAddCommGroups

section FiniteTypeLocallyConstantModules

variable {Λ : Type w} [Ring Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]

/-- A module-valued sheaf is locally constant of finite type when its local constant models are
finite `Λ`-modules. -/
abbrev IsFiniteTypeLocallyConstantModule (F : Sheaf J (ModuleCat.{w} Λ)) : Prop :=
  IsLocallyConstantWith (J := J) (fun M : ModuleCat.{w} Λ ↦ Module.Finite Λ M) F

namespace IsFiniteTypeLocallyConstantModule

end IsFiniteTypeLocallyConstantModule

/-- The object property of locally constant sheaves of finite `Λ`-modules. -/
abbrev finiteTypeLocallyConstantModule (J : GrothendieckTopology C) (Λ : Type w) [Ring Λ]
    [HasWeakSheafify J (ModuleCat.{w} Λ)]
    [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)] :
    ObjectProperty (Sheaf J (ModuleCat.{w} Λ)) :=
  fun F ↦ IsFiniteTypeLocallyConstantModule F

end FiniteTypeLocallyConstantModules

end Sheaf

end CategoryTheory
