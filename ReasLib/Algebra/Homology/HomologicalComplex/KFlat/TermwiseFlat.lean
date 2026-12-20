/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat homological complexes with flat terms

This file owns the conjunction used by flat-resolution constructions before passage to a
homotopy or derived category.  Keeping it as an `ObjectProperty` makes closure and inverse-image
APIs available without introducing application-specific `Good` classes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace HomologicalComplex.KFlat

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type*} [AddMonoid I] [DecidableEq I]
variable (c : ComplexShape I) [c.TensorSigns]

/-- The object property of homological complexes that are both K-flat and termwise flat. -/
@[stacks 06YY "homological-complex owner"]
def termwiseFlat : ObjectProperty (HomologicalComplex C c) :=
  fun K ↦ K.IsKFlat ∧ K.IsTermwiseFlat

namespace termwiseFlat

end termwiseFlat

end HomologicalComplex.KFlat
