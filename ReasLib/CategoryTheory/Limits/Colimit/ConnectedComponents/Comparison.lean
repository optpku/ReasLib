/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Colimit.ConnectedComponents.Basic

/-!
# Comparison for componentwise colimits

This module compares the coproduct of the connected-component colimits of an arbitrary diagram
on `J` with its chosen total colimit and records the comparison's computation and naturality API.
-/

@[expose] public section

open CategoryTheory

universe v u vJ uJ

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type u} [Category.{v} C]

namespace componentColimitIso

end componentColimitIso

end CategoryTheory.Limits
