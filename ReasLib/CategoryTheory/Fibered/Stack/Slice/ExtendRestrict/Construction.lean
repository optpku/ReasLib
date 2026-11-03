/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Extend.Functor
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Restrict.Functor
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extension and restriction for stacks over a slice

The topology-independent extension and restriction strict pseudofunctors preserve the
appropriate stack conditions.  Restricting them to those object properties gives the two
canonical functors between `Localized J U` and `OverSlice J U`.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace Extend

namespace functor

end functor

end Extend

namespace Restrict

namespace functor

end functor

end Restrict

end StackOver.Localization

end CategoryTheory
