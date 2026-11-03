/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Units

/-!
# Maps of additive units sheaves

This file constructs the morphism on additive units sheaves induced by a
morphism of commutative-ring sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A Q R : Sheaf J CommRingCat.{max u v}}
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]

end CategoryTheory.Sheaf
