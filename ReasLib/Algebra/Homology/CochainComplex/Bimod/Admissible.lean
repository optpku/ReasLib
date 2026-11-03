/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Admissible
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
public import ReasLib.CategoryTheory.Monoidal.Bimod.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Admissible sequences of modules over cochain monoids

Admissibility forgets the differential while retaining the action of the coefficient monoid.  It
therefore lives on right module objects, rather than on their underlying cochain complexes.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable [MonoidalCategory (CochainComplex C ℤ)]
variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable {A : Mon (CochainComplex C ℤ)}

variable [Preadditive (CochainComplex C ℤ)]
variable [MonoidalPreadditive (CochainComplex C ℤ)]

end CategoryTheory.Bimod

end
