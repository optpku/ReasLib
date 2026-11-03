/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Groupoids.Pullback.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.Stack.Pullback.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of fixed-base pullback for stacks in groupoids

The neutral groupoid-fibred pullback pseudofunctor is precomposed with the canonical forgetful
pseudofunctor from stacks in groupoids. Continuity and pullback preservation prove that every image
object is a stack on the source site; the generic full-subbicategory lift then supplies all
non-Prop action and coherence data without rebuilding them.
-/

@[expose] public section

noncomputable section

universe uC uD uS vC vD vS

namespace CategoryTheory

open Bicategory Limits ObjectProperty
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace StackOver.Groupoids.Pullback

end StackOver.Groupoids.Pullback

namespace StackOver.Groupoids

end StackOver.Groupoids

end CategoryTheory
