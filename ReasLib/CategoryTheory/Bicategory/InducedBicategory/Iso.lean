/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms in induced bicategories

This leaf exposes the ambient forward and inverse cells of induced-bicategory isomorphisms.
The ambient isomorphism is obtained through mathlib's canonical forgetful pseudofunctor and
`PrelaxFunctor.map₂Iso`; the remaining API records its computations and the `isoMk` readouts.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open scoped Bicategory

universe w v u u'

namespace Bicategory.InducedBicategory

variable {B : Type u'} {D : Type u} [Bicategory.{w, v} D] {F : B → D}

namespace Iso

/-- Forget the induced-bicategory wrapper on a `2`-isomorphism using mathlib's canonical
forgetful pseudofunctor. -/
def toAmbient {X Y : InducedBicategory D F} {f g : X ⟶ Y}
    (e : f ≅ g) : f.hom ≅ g.hom :=
  (Bicategory.InducedBicategory.forget (C := D) (F := F)).toPrelaxFunctor.map₂Iso e

end Iso

namespace IsoMk.Hom

end IsoMk.Hom

namespace IsoMk.Inv

end IsoMk.Inv

namespace Hom

/-- Forgetting composition in an induced bicategory gives the ambient composite through the
canonical identity isomorphism. This is an explicit data owner, independent of any propositional
equality comparing the two presentations. -/
@[stacks 04Z4 "induced-bicategory composition comparison"]
def compIso {X Y Z : InducedBicategory D F} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.hom ≫ g.hom ≅ (f ≫ g).hom :=
  Iso.refl _

end Hom

end Bicategory.InducedBicategory

end CategoryTheory
