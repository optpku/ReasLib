/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Concrete

/-!
# Range factorizations in the category of rings

This file gives the canonical functorial factorization of a ring homomorphism through its range.
It is a neutral dependency for sheaf, module, and other categorical applications.
-/

@[expose] public section

open CategoryTheory

universe u

namespace RingCat

/-- The range of the homomorphism represented by an arrow in `RingCat`. -/
def rangeObject (f : Arrow RingCat.{u}) : RingCat.{u} :=
  RingCat.of f.hom.hom.range

/-- The surjective range restriction from the source of a ring arrow to its range. -/
def rangeRestriction (f : Arrow RingCat.{u}) : f.left ⟶ rangeObject f :=
  RingCat.ofHom f.hom.hom.rangeRestrict

/-- The injective inclusion from the range of a ring arrow into its target. -/
def rangeInclusion (f : Arrow RingCat.{u}) : rangeObject f ⟶ f.right :=
  RingCat.ofHom (Subring.subtype f.hom.hom.range)

end RingCat
