/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Graded
public import ReasLib.CategoryTheory.Preadditive.InducedWideCategory
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero categories

This leaf packages the degree-zero part of a graded category through mathlib's
`WideSubcategory`, retaining the ambient objects and only degree-zero morphisms.
-/

@[expose] public section

namespace CategoryTheory

universe x w v u

namespace GradedCategory

section

open Limits
variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C]
variable [GradedCategory R C ι]

/-- The morphism property selecting the degree-zero component of each hom module. -/
def degreeZeroMorphismProperty : MorphismProperty C :=
  fun X Y f ↦ f ∈ GradedCategory.homDegree (R := R) (ι := ι) X Y 0

namespace degreeZeroMorphismProperty

end degreeZeroMorphismProperty

namespace DegreeZero

end DegreeZero

end

section

variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {R : Type w} [Ring R] {C : Type u} [Category.{v} C] [Preadditive C]
variable [GradedCategory R C ι]

namespace degreeZeroMorphismProperty

end degreeZeroMorphismProperty

namespace DegreeZero

end DegreeZero

end

end GradedCategory

end CategoryTheory
