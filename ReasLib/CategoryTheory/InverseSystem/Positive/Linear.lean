/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Positive

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.PNatInverseSystem

namespace LinearHom

variable {C : Type u} [Category.{v} C] {A B : PNatInverseSystem C}

end LinearHom

end CategoryTheory.PNatInverseSystem
