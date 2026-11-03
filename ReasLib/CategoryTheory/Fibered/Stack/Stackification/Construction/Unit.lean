/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentEffectivity
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.Basic

/-!
# The comparison into cover descent objects

The comparison maps an original fibre object to its descent datum on the maximal
cover. Restriction comparisons use the original pseudofunctor's actual
composition maps in both directions.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
