/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Module
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import ReasLib.CategoryTheory.ShortComplex.Admissible

@[expose] public section

/-!
# Admissibility for Cochain Complexes

This leaf specializes graded-forgetful admissibility to cochain complexes.
It exposes both the general cochain-complex API and the established
differential-graded-module names for complexes of modules over a ring.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

section

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C]

/-- The canonical functor from cochain complexes to graded objects, obtained by forgetting the
differential. -/
abbrev forgetToGraded : CochainComplex C ℤ ⥤ GradedObject ℤ C :=
  HomologicalComplex.forget C (ComplexShape.up ℤ)

end

section

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]

end

section

variable {A : Type u} [Ring A]

/-- The canonical graded-forgetful functor for differential graded `A`-modules represented by
cochain complexes of `A`-modules. -/
abbrev dgModuleUnderlyingGradedHomSystem :
    CochainComplex (ModuleCat A) ℤ ⥤ GradedObject ℤ (ModuleCat A) :=
  forgetToGraded (ModuleCat A)

end

end CochainComplex
