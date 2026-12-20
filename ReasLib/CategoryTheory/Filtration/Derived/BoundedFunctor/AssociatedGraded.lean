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

public import ReasLib.CategoryTheory.Filtration.Derived.AssociatedGraded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded associated-graded functors

This leaf supplies the whole associated-graded counterparts of the bounded graded-piece
functors.  Each boundedness convention exposes the homotopy-level functor, its inversion
condition, the descended localization lift, and the factorization isomorphism under the same
namespace layout.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.AssociatedGraded

/-- The bounded-below homotopy-to-derived associated-graded functor. -/
@[stacks 05S6 "bounded-below finite filtered associated-graded functor"]
noncomputable def homotopy :
    HomotopyCategory.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤
      DerivedCategory.Plus (GradedObject ℤ C) :=
  (FilteredObject.Finite.AssociatedGraded.functor C).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh

end Plus.AssociatedGraded

end CategoryTheory.FilteredObject.FiniteDerived
