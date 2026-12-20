/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

-- Import decisions:
-- * The co-Grothendieck projection and `Grpd` are present in the public
--   object and morphism actions.
-- * The bundled fibred-in-groupoids target is part of those result types.
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Cartesian
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence

/-!
# Basic co-Grothendieck maps over a fixed base

The object and `1`-cell layers of the co-Grothendieck realization before they
are assembled into a pseudofunctor.
-/

@[expose] public section

universe w v₁ v₂ u

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

variable {𝒞 : Type u} [Category.{v₁} 𝒞]

/-- The functor induced by a strong transformation, bundled over the unchanged base. This is the
general based-category layer of the co-Grothendieck construction and does not require the fibers
to be groupoids. -/
def mapBased
    {F G : LocallyDiscrete 𝒞ᵒᵖ ⥤ᵖ Cat.{v₂, w}} (α : F ⟶ G) :
    BasedCategory.ofFunctor (forget F) ⥤ᵇ
      BasedCategory.ofFunctor (forget G) :=
  BasedFunctor.ofFunctor (map α) (map_comp_forget α)

end CategoryTheory.Pseudofunctor.CoGrothendieck
