/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom categories of bundled stacks

The bicategory `StackOver J` is a full induced subbicategory of the bicategory of fibred
categories over the base.  This file exposes the resulting equivalence between each stack Hom
category and its ambient fibred-category Hom category.

## Main declarations

* `CategoryTheory.StackOver.Hom.ambientEquivalence` — the canonical local equivalence.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace SheafMap

end SheafMap

end StackOver.Hom

namespace StackOver.Hom.PresheafMap

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom.PresheafMap

end CategoryTheory
