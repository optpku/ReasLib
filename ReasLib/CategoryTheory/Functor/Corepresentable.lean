/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Corepresentability criteria for type-valued functors

An initial object in the category of elements gives a corepresentation.  A small jointly
generating family of elements, together with limit preservation, supplies such an initial object.
-/

@[expose] public section

open CategoryTheory Limits

universe w v u uI

namespace CategoryTheory.Functor

section

variable {C : Type u} [Category.{v} C]
  [HasLimitsOfSize.{v, v, v, u} C]
variable (F : C ⥤ Type w) [PreservesLimitsOfSize.{v, v} F]
variable {I : Type uI} [Small.{v} I]
variable (X : I → C) (x : ∀ i : I, F.obj (X i))

end

end CategoryTheory.Functor
