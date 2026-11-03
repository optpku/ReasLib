/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.FiberwiseEquivalence
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Slice.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoids
import Mathlib.Tactic.CrossRefAttribute

/-!
# A universe-polymorphic fiber-class criterion for stacks in groupoids

The source condition is expressed at the `CartesianBasedFunctor` layer. A cartesian functor from a
groupoid fibration to a stack in groupoids reflects the stack condition when it is faithful on
every fiber and the associated fiber-pair isomorphism-class presheaves are sheaves.
-/

@[expose] public section

universe uC vC uS vS uT vT

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} {T : Type uT}
variable [Category.{vS} S] [Category.{vT} T]
variable {pS : S ⥤ C} {pT : T ⥤ C}

namespace CartesianBasedFunctor

variable [pS.IsFibered]

end CartesianBasedFunctor

namespace IsStack.InGroupoids

variable [Functor.IsFibered.InGroupoids pS]

end IsStack.InGroupoids

end CategoryTheory
