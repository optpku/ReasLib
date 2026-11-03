/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Induced
public import ReasLib.CategoryTheory.Subobject.Image

/-!
# Image Subobject Helpers for Filtrations

Lemmas connecting image subobjects to quotient filtrations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasImages C]

namespace IndexedFiltration

variable [HasPullbacks C]
variable {I : Type*} [Preorder I] {X Y : C}

end IndexedFiltration

end CategoryTheory
