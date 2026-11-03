/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentObjects
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Gluing morphisms between cover descent objects

Representatives of the supplied local morphisms determine an actual bound
cover and component arrows. The original prestack condition makes these
components commute globally with the original descent data. It is an explicit
input to that law; no fullness or Hom-gluing witness is assumed for the new
category.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
