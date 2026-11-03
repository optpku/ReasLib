/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.HomConditions
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification

/-!
# Canonical stackification from the original fibred projection

The original fibredness supplies the internal cleavage. The target, comparison,
local Hom preimages and local object models are the explicit local descent
construction; no model or presentation is required from the caller.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v uX vX

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) [p.IsFibered]

variable [hG : Functor.IsFibered.InGroupoids p]

end CategoryTheory.Functor.StackificationConstruction
