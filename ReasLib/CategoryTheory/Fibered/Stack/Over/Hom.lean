/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of bundled stacks

This file exposes the ambient, based, total-category, and fiberwise views of a morphism of
bundled stacks, together with constructors and round-trip computation lemmas.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace toMorIso

end toMorIso

namespace ofBasedFunctor

end ofBasedFunctor

end StackOver.Hom

end CategoryTheory
