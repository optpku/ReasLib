/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentHom
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Flattening a descent datum of cover descent objects

The outer cover and each supplied object's stored cover determine the bound
cover. Transition arrows are read from actual representatives of the supplied
descent morphisms. Native coherence maps of the original pseudofunctor place
them in the original Hom presheaf before amalgamation.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion.ObjectGluing

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})
variable {U : C} (R : J.Cover U)

namespace Index

end Index

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion.ObjectGluing
