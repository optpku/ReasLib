/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification

/-!
# Actual local preimages for the comparison Hom presheaves

Local surjectivity uses the stored representative cover and original Cartesian
factors. Local injectivity uses the original local-equality sieve.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uX vX

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage) [p.IsFibered]

end CategoryTheory.Functor.StackificationConstruction
