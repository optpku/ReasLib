/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties

/-!
# Precomposition from induced hom-categories to the ambient bicategory

An induced bicategory has the same `1`- and `2`-morphisms as its ambient
bicategory. This module packages the recurring operation that first forgets an
induced morphism and then precomposes it by an ambient morphism.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Bicategory

universe w v u u'

namespace Bicategory.InducedBicategory

variable {B : Type u'} {D : Type u} [Bicategory.{w, v} D] {F : B → D}

/-- Precomposition from an induced hom-category to an ambient hom-category. The source of `i`
need not lie in the induced bicategory; only its target is required to be the ambient object
underlying `Y`. -/
noncomputable abbrev precompToAmbient
    (Z : InducedBicategory D F) {X : D} {Y : InducedBicategory D F}
    (i : X ⟶ F Y) :
    (Y ⟶ Z) ⥤ (X ⟶ F Z) :=
  (homEquivalence Y Z).inverse ⋙ Bicategory.precomp (F Z) i

end Bicategory.InducedBicategory

end CategoryTheory
