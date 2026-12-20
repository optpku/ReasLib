/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom
public import ReasLib.CategoryTheory.Sites.Topos.Point.TypeImage
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Site points recovered from topos points

This module constructs the site point represented by the inverse image of a
topos point on sheafified representables.  The point's fiber is explicit;
the cofilteredness, smallness, and covering conditions are separate theorem
interfaces so downstream users can reuse the construction independently of
their eventual proofs.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite Functor

universe u v

noncomputable section

namespace CategoryTheory.MorphismOfTopoiIn

open scoped GrothendieckTopology.SheafifiedRepresentable

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

/-- The fiber functor on a site obtained by evaluating a topos point on sheafified
representables. -/
abbrev sitePointFiber
    [HasWeakSheafify J (Type (max u v))]
    (p : MorphismOfTopoiIn J typesGrothendieckTopology.{max u v}) :
    C ⥤ Type (max u v) :=
  J.sheafifiedRepresentableFunctor ⋙ p.typeInverseImage

namespace ToSitePoint

end ToSitePoint

end CategoryTheory.MorphismOfTopoiIn
