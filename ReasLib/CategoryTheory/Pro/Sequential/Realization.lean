/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Pro.Sequential.Presentation

/-!
# Realization of sequential representatives as pro-morphisms

This leaf sends an explicit monotone representative to the canonical morphism between the
associated pro-objects and records its identity and composition computations.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type u} [Category.{v} C] {X Y : ℕᵒᵖ ⥤ C}

/-- The class in `colim_m Hom(X_m, Y_n)` represented by the level map at `n`. -/
private noncomputable def classAt (r : Pro.SequentialHom X Y) (n : ℕ) :
    (colimit (X.op ⋙ yoneda)).obj (op (op (Y.obj (op n)))) :=
  (colimit.ι (X.op ⋙ yoneda) (op (op (r.reindex n)))).app
    (op (op (Y.obj (op n)))) (r.hom.app (op n)).op

end CategoryTheory.Pro.SequentialHom
