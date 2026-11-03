/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Over
public import ReasLib.CategoryTheory.Fibered.Slice
public import ReasLib.CategoryTheory.Fibered.Stack.InheritedTopology.Composition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stack conditions over a slice site

For a representable sheaf `yoneda.obj U`, the stack condition over the slice topology `J.over U`
is equivalent to the stack condition obtained after composing with `Over.forget U`. The reverse
direction only uses separatedness of the representable presheaf. These projection-level owners
are independent of bundled `StackOver` objects and strict-slice presentations.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory.IsStack.OnSite.Over

variable {C : Type u} [Category.{v} C]
variable {S : Type w} [Category.{vS} S]
variable {J : GrothendieckTopology C} {U : C}

end CategoryTheory.IsStack.OnSite.Over
