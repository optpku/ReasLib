/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Plus
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Plus.Localization
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus.Localization
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty

/-!
# Bounded complexes with a termwise object property

This file combines the independent notions of boundedness and termwise membership in an object
property.  It is the reusable owner for constructions such as strictly perfect complexes, rather
than a specialization to module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The object property of bounded cochain complexes whose terms satisfy `P`. -/
def boundedTermsIn (P : ObjectProperty C) : ObjectProperty (CochainComplex C ℤ) :=
  CochainComplex.bounded C ⊓ CochainComplex.termsIn P

/-- Bounded cochain complexes whose terms satisfy `P`, as a full subcategory. -/
abbrev BoundedTermsIn (P : ObjectProperty C) :=
  (boundedTermsIn P).FullSubcategory

namespace BoundedTermsIn

variable {P : ObjectProperty C}

/-- The canonical inclusion of bounded termwise-`P` complexes. -/
abbrev ι : BoundedTermsIn P ⥤ CochainComplex C ℤ :=
  ObjectProperty.ι _

end BoundedTermsIn

end CochainComplex
