/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Basic
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom

/-!
# Point fibers of sheafified representables

This module provides the canonical generators of the point fiber of a
sheafified representable and the fine-grained stalkwise comparison API they
induce.  It is independent of Chapter 7 and is intended for any argument that
tests morphisms of sheaves at points.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

universe w v u w'

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The canonical generator of the point fiber of `uliftYoneda.obj U` associated to
`x : q.fiber.obj U`. -/
noncomputable abbrev uliftYonedaGenerator
    (q : GrothendieckTopology.Point.{w'} J) (U : C) :
    q.fiber.obj U →
      q.presheafFiber.obj (CategoryTheory.uliftYoneda.{max u v w'}.obj U) :=
  fun x ↦
    q.toPresheafFiber U x (CategoryTheory.uliftYoneda.{max u v w'}.obj U)
      (ULift.up (𝟙 U))

namespace SheafifiedRepresentable

/-- The canonical element of the stalk of the sheafified representable associated to
`x : q.fiber.obj U`. -/
noncomputable def stalkElement
    [HasWeakSheafify J (Type (max u v w'))]
    (q : GrothendieckTopology.Point.{w'} J) (U : C) (x : q.fiber.obj U) :
    (q.sheafFiber (A := Type (max u v w'))).obj
      (J.uliftSheafifiedRepresentable.{max u v w', v, u} U) :=
  (q.presheafFiber (A := Type (max u v w'))).map
      (CategoryTheory.toSheafify J
        (CategoryTheory.uliftYoneda.{max u v w'}.obj U))
    (uliftYonedaGenerator (q := q) U x)

end SheafifiedRepresentable

end CategoryTheory.GrothendieckTopology.Point
