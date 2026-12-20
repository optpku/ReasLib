/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Admissible
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative flatness for monoid objects in cochain complexes

This file owns the presentation-independent fixed-base conditions used for good differential
graded modules.  An algebra is a monoid object in cochain complexes and a right DG module is a
one-sided bimodule.  Graded flatness is measured after the canonical monoidal functor forgetting
the differential, while K-flatness is measured by the balanced tensor product itself.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable [MonoidalCategory (CochainComplex C ℤ)]

variable {A : Mon (CochainComplex C ℤ)}

section

variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

end

section

variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- A right module over a cochain monoid is relatively K-flat when balanced tensoring with every
acyclic left module produces an acyclic cochain complex. -/
@[stacks 0FSA "generic relative K-flatness"]
def IsKFlat (M : RightModule A) : Prop :=
  ∀ N : LeftModule A, HomologicalComplex.Acyclic N.X →
    HomologicalComplex.Acyclic (tensor M N)

/-- Relatively K-flat right modules over a cochain monoid as an object property. -/
abbrev kFlatObjects (A : Mon (CochainComplex C ℤ)) :
    ObjectProperty (RightModule A) :=
  fun M ↦ IsKFlat M

end

section

variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

end

namespace LeftModule

section

variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

end

section

variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

/-- A left module over a cochain monoid is relatively K-flat when balanced tensoring every
acyclic right module with it produces an acyclic cochain complex. -/
@[stacks 0FSA "generic relative K-flatness for left modules"]
def IsKFlat (N : LeftModule A) : Prop :=
  ∀ M : RightModule A, HomologicalComplex.Acyclic M.X →
    HomologicalComplex.Acyclic (tensor N M)

/-- Relatively K-flat left modules over a cochain monoid as an object property. -/
@[stacks 0FSA "generic K-flat left module object property"]
abbrev kFlatObjects (A : Mon (CochainComplex C ℤ)) :
    ObjectProperty (LeftModule A) :=
  fun N ↦ IsKFlat N

end

section

variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]

end

end LeftModule

end CategoryTheory.Bimod

end
