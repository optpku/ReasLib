/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.HomotopyCategory.Lift
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Additive
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy.Flip

/-!
# Totalization of double complexes on homotopy categories

The raw totalization functor and its composite with the double-complex flip both preserve
homotopy. Hence they descend from the homotopy category of complexes of cochain complexes to the
homotopy category of cochain complexes.

The names `direct` and `flipped` describe the formal implementation. This avoids conflating the
two formal coordinates with the textbook conventions for first and second totalization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomotopyCategory

noncomputable section

universe v u

namespace HomologicalComplex₂.HomotopyTotal

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCountableCoproducts C]

/-- Raw coproduct totalization of cochain double complexes. -/
noncomputable abbrev rawDirect :
    HomologicalComplex₂ C (up ℤ) (up ℤ) ⥤ CochainComplex C ℤ :=
  totalFunctor C (up ℤ) (up ℤ) (up ℤ)

/-- Raw totalization after exchanging the two coordinates of a cochain double complex. -/
noncomputable abbrev rawFlipped :
    HomologicalComplex₂ C (up ℤ) (up ℤ) ⥤ CochainComplex C ℤ :=
  flipFunctor C (up ℤ) (up ℤ) ⋙ rawDirect C

end HomologicalComplex₂.HomotopyTotal
