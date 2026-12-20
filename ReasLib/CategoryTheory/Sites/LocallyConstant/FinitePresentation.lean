/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally constant sheaves with finitely presented module models

The local constant models of a module-valued sheaf may be required to be finitely
presented over the coefficient ring.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [Ring Λ]

namespace LocallyConstant

variable [HasWeakSheafify J (ModuleCat.{max u v w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{max u v w} Λ)]

/-- A module-valued sheaf has finitely presented local constant models when every slice
site admits a covering on which it is constant with finitely presented module values. -/
@[stacks 093T "finite-presentation constant models"]
abbrev IsFinitePresentation
    (F : Sheaf J (ModuleCat.{max u v w} Λ)) : Prop :=
  IsLocallyConstantWith (J := J)
    (fun M : ModuleCat.{max u v w} Λ ↦ Module.FinitePresentation Λ M) F

/-- The object property selecting locally constant module sheaves with finitely presented
constant models. -/
abbrev finitePresentation :
    ObjectProperty (Sheaf J (ModuleCat.{max u v w} Λ)) :=
  fun F ↦ IsFinitePresentation F

namespace IsFinitePresentation

end IsFinitePresentation

end LocallyConstant

end CategoryTheory.Sheaf
