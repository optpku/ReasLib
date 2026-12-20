/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import ReasLib.CategoryTheory.Sites.Point.SheafifiedRepresentable

/-!
# Point fibers and separating sections

This module gives the point-fiber API used to turn equality of germs into
refinements and to package section-separating families of points as jointly
isomorphism-reflecting stalk functors.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

universe w v u w' w''

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A small type-valued sheaf viewed in the larger point-fiber universe by `ULift`. -/
abbrev uliftSheaf (ℱ : Sheaf J (Type w')) : Sheaf J (Type (max u v w')) :=
  (sheafCompose J
    (CategoryTheory.uliftFunctor.{max u v, w'} : Type w' ⥤ Type (max u v w'))).obj ℱ

end CategoryTheory.GrothendieckTopology.Point
