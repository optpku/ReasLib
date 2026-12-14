/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.CategoryTheory.Filtration.Functors
public import ReasLib.CategoryTheory.Filtration.Induced
public import ReasLib.CategoryTheory.Filtration.Strict
public import ReasLib.CategoryTheory.Filtration.ZeroMorphisms
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic Abelian Constructions for Filtered Objects

This file owns the canonical filtered coimage-image comparison and its graded exact rows.
The generic induced-subobject and quotient-filtered-object constructions live in
`ReasLib.CategoryTheory.Filtration.Induced`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace DecreasingFilteredObject

section SubobjectGraded

variable (A : DecreasingFilteredObject C) [Abelian C] (X : Subobject A.obj)

namespace Subobject.Graded

end Subobject.Graded

end SubobjectGraded

end DecreasingFilteredObject

namespace DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable [Abelian C]
variable {A B : DecreasingFilteredObject C}

/-! ## Filtered coimages and images -/

/-- The filtered coimage, with quotient filtration induced from the source. -/
abbrev coimage (f : A ⟶ B) : DecreasingFilteredObject C :=
  { obj := Abelian.coimage f.hom
    filtration := A.filtration.quotient (Abelian.coimage.π f.hom) }

/-- The filtered image, obtained by transporting the induced filtration on the image subobject to
the canonical abelian image object. -/
abbrev image (f : A ⟶ B) : DecreasingFilteredObject C :=
  (B.subobject (imageSubobject f.hom)).ofIso
    (imageSubobjectIso f.hom ≪≫ (Abelian.imageIsoImage f.hom).symm)

namespace CoimageImageComparison
namespace Subobject

end Subobject
end CoimageImageComparison

namespace Image

end Image

end DecreasingFilteredObject.Hom

end CategoryTheory
