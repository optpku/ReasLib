/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.GroupoidTarget
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom

/-!
# Maps on fibrewise components

A morphism of categories fibred in setoids induces a natural transformation between their
presheaves of fibrewise isomorphism classes. This is the domain-specific specialization of the
neutral based-functor action used by later component constructions.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Setoids

end FiberedCategoryOver.Setoids

end CategoryTheory
