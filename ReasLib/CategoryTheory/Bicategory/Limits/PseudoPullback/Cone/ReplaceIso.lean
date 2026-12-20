/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone

/-!
# Replacement of the comparison of a pseudopullback cone

The outer comparison can be replaced while retaining the apex and projections.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/-- Rebuild a pseudopullback cone with the same apex and projections, replacing
only the outer comparison 2-isomorphism. -/
def replaceIso (sq : PseudoPullbackCone f g) (iso' : sq.fst ≫ f ≅ sq.snd ≫ g) :
    PseudoPullbackCone f g where
  pt := sq.pt
  fst := sq.fst
  snd := sq.snd
  iso := iso'

end CategoryTheory.Bicategory.PseudoPullbackCone

