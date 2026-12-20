/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.CategoryTheory.Filtration.FiniteInjective.GradedPiece
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive Extensions from Finite Filtered-Injective Objects

This module packages an additive filtered extension together with its associated-graded and
forgetful comparisons. The package is independent of any derived-category construction and can
be reused whenever a functor is first defined on finite filtered-injective objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.FilteredObject.Finite.FilteredInjective

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]

/-- An additive filtered extension of `T : A ⥤+ B` from finite filtered-injective objects.
The associated-graded and forgetful comparisons are isomorphisms of functors, so downstream
constructions do not depend on a particular split presentation of a filtered-injective object. -/
@[stacks 05U0 "filtered extension datum"]
structure Extension (T : A ⥤+ B) where
  /-- The additive functor taking finite filtered-injective objects to finite filtered objects. -/
  functor : category A ⥤+ FilteredObject.Finite B ℤᵒᵖ
  /-- Taking the `p`-th graded piece of the extension agrees naturally with applying `T` to the
  original `p`-th graded piece. -/
  gradedIso : ∀ p : ℤ,
    functor.obj ⋙ FilteredObject.Finite.AssociatedGraded.functor B ⋙ GradedObject.eval p ≅
      inclusion A ⋙ FilteredObject.Finite.AssociatedGraded.functor A ⋙
        GradedObject.eval p ⋙ T.obj
  /-- Forgetting the resulting filtration recovers the restriction of the original functor. -/
  forgetIso :
    functor.obj ⋙ FilteredObject.Finite.forget B ℤᵒᵖ ≅
      forget A ⋙ T.obj

end CategoryTheory.FilteredObject.Finite.FilteredInjective
