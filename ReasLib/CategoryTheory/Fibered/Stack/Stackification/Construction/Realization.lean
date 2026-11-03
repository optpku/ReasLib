/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Unit
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.HomDescent
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-!
# Realizing the stackification stages over the original base

The supplied cleavage determines the local-arrow cleavage. The completed fibre
pseudofunctor is realized by the native co-Grothendieck category. Its comparison
uses the original Cartesian factor and the explicit unit restriction comparison.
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
