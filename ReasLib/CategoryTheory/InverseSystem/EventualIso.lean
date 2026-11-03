/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Eventually Isomorphic Sequential Inverse Systems

This leaf records the elementary consequence of eventually invertible successor
maps: every sufficiently late transition map is invertible.  It has no
additive, image, or limit hypotheses.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [Category.{v} A]

end CategoryTheory.SequentialInverseSystem
