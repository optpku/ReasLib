/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.CategoryTheory.Sites.Torsor.Basic
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal

/-!
# The underlying sheaf of a torsor

For a fixed sheaf of groups on a site, torsors and their equivariant maps form a
category. The functor `carrierFunctor` sends a torsor to its underlying sheaf of sets
and an equivariant map to its underlying sheaf morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.Sheaf.Torsor

/-- The functor sending a torsor to its underlying sheaf of sets. -/
def carrierFunctor
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {H : Sheaf J GrpCat.{max u v}} :
    Torsor.cat H ⥤ Sheaf J (Type (max u v)) where
  obj P := P.carrier
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory.Sheaf.Torsor
