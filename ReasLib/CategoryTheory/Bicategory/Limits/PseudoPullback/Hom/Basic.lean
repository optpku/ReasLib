/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoCone.Hom
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Construction

/-!
# Basic morphism projections for readable pseudopullback cones

This leaf gives the readable four-field presentation its bicategory structure and exposes the
apex, comparison, and leg-cell projections of its morphisms and `2`-morphisms. The structure is
induced from the generic varying-apex `PseudoCone` bicategory; no second notion of cone map is
introduced.

The noninvertible leg cells are available in every bicategory. Their `Iso` views require local
groupoidality, but do not require the constructor, computation, normalization, or bilimit layers.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

end Bicategory.PseudoPullbackCone

end CategoryTheory
