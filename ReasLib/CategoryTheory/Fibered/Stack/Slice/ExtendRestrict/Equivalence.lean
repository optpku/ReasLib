/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Inverse
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Slice.ExtendRestrict.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence induced by extension and restriction

The topology-independent strict inverse between extension and restriction restricts to the
stack object properties.  This file exports the resulting round trips and biequivalence
instances.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Localization

variable {J : GrothendieckTopology C}

namespace Extend.restrict

end Extend.restrict

namespace Restrict.extend

end Restrict.extend

namespace Extend

end Extend

namespace Restrict

end Restrict

end StackOver.Localization

end CategoryTheory
