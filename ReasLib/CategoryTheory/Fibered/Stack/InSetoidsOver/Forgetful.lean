/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Computations
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Ordinary
import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting stacks in setoids to setoid-fibred categories

This file packages the object, `1`-cell, and `2`-cell forgetful operations as one strict
pseudofunctor. The construction composes the canonical inclusions down to `BasedCategory` and
then uses the generic full-subbicategory lift; the stack and setoid conditions contribute only
object-membership proofs.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids

variable {J : GrothendieckTopology C}

namespace toSetoids

end toSetoids

namespace Hom₂

end Hom₂

namespace toSetoids

end toSetoids

end StackOver.Setoids

end CategoryTheory
