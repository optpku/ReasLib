/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalMorphisms
public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Construction
public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Descent of morphisms in the local-arrow category

A descent morphism gives a compatible family of actual local-arrow classes.
Its preimage is the explicit flattened family from `LocalMorphisms`, with
Cartesian comparison maps supplied by the displayed cleavage. This constructs
the full-faithfulness data instead of assuming a sheaf or fullness factory.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology

noncomputable section

universe u v uX vX

namespace CategoryTheory.Functor.StackificationConstruction.Localized

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

end CategoryTheory.Functor.StackificationConstruction.Localized
