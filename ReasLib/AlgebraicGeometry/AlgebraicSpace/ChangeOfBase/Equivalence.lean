/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Change-of-base equivalence for algebraic spaces

A morphism `g : S ⟶ S'` induces an equivalence between algebraic spaces over `S` and
objects of `Over (ofOver (Over.mk g))`, i.e. algebraic spaces over `S'` equipped with a
morphism to `S` over `S'`. The forward functor is `j_!` together with the canonical
structure morphism; the inverse is the Type `u` fiber of that structure morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The original atlas's structure map to `S`, recovered by native Yoneda fullness. -/
def restrictOverAtlasIndex {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : AtlasInput.scheme X.left ⟶ Over.mk g :=
  yoneda.preimage (AtlasInput.map X.left ≫ X.hom)

/-- The original atlas scheme, viewed over `S` through its actual structure map. -/
def restrictOverAtlas {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) : Over S :=
  Over.mk (restrictOverAtlasIndex X).left

/-- Rebasement keeps exactly the original atlas's underlying scheme. -/
@[simp]
theorem restrictOverAtlas_left {S S' : Scheme.{u}} {g : S ⟶ S'}
    (X : Over (ofOver (Over.mk g))) :
    (restrictOverAtlas X).left = (AtlasInput.scheme X.left).left := rfl

namespace RestrictOverDiagonal

variable {S S' : Scheme.{u}} {g : S ⟶ S'} (X : Over (ofOver (Over.mk g)))
variable {T : Over S}

end RestrictOverDiagonal

namespace RestrictOverAtlasPullback

variable {S S' : Scheme.{u}} {g : S ⟶ S'} (X : Over (ofOver (Over.mk g)))
variable {T : Over S} 

end RestrictOverAtlasPullback

end AlgebraicGeometry.AlgebraicSpace
