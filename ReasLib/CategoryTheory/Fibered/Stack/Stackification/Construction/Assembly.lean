/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.FiberTransport
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.DescentEffectivity
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic

/-!
# The stack target and comparison of the local descent construction

The target uses the actual completion fibres and their native realization.
The comparison retains the original object, local-arrow and descent maps.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uX vX

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

end CategoryTheory.Functor.StackificationConstruction
