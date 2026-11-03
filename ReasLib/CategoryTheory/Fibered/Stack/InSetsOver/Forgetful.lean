/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Forgetful
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting stacks in sets to set-fibred categories

The canonical forgetful operation is packaged here as a strict pseudofunctor, including its
`2`-cell action. It reuses the stack-in-setoids forgetful pseudofunctor and the generic lift to
the full subbicategory selected by discrete fibrations.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets

variable {J : GrothendieckTopology C}

namespace toSets

end toSets

namespace Hom₂

end Hom₂

namespace toSets

end toSets

end StackOver.Sets

end CategoryTheory
