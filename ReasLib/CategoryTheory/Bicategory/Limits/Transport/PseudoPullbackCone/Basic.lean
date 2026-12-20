/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Mapping readable pseudopullback cones

This module contains the object-level action of a pseudofunctor on the readable four-field
presentation of a pseudopullback cone. It is independent of the walking-cospan normalization,
cone morphisms, and universal properties.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe uB vB wB uD vD wD

namespace CategoryTheory

open Bicategory

namespace Pseudofunctor

variable {B : Type uB} {D : Type uD}
variable [Bicategory.{wB, vB} B] [Bicategory.{wD, vD} D]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/-- Map a readable pseudopullback cone along a pseudofunctor. The comparison is conjugated by
the pseudofunctor's composition constraints, so no strictness assumption is required. -/
def mapPseudoPullbackCone (H : Pseudofunctor B D)
    (P : Bicategory.PseudoPullbackCone f g) :
    Bicategory.PseudoPullbackCone (H.map f) (H.map g) where
  pt := H.obj P.pt
  fst := H.map P.fst
  snd := H.map P.snd
  iso := (H.mapComp P.fst f).symm ≪≫ H.map₂Iso P.iso ≪≫ H.mapComp P.snd g

-- Data audit: `mapPseudoPullbackCone` depends only on `propext`, `Classical.choice`, and
-- `Quot.sound`; in particular, its apex, legs, and square comparison do not depend on
-- `sorryAx`.

end Pseudofunctor

end CategoryTheory
