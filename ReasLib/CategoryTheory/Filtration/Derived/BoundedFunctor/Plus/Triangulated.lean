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

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import ReasLib.CategoryTheory.Pretriangulated.Functor.Localization.Lift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exact bounded-below finite filtered derived functors

This leaf registers the shift and exactness structures of the bounded-below graded-piece and
forgetful homotopy functors and transports them through their explicit localization lifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.GradedPiece.Homotopy

/-- The bounded-below graded-piece homotopy functor commutes with integer shifts. -/
@[stacks 05S6 "bounded-below finite filtered graded-piece functor"]
noncomputable instance commShift (p : ℤ) :
    (Plus.GradedPiece.homotopy C p).CommShift ℤ :=
  inferInstanceAs
    ((((FilteredObject.Finite.AssociatedGraded.functor C ⋙ GradedObject.eval p).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh)).CommShift ℤ)

end Plus.GradedPiece.Homotopy

namespace Plus.Forget.Homotopy

/-- The bounded-below forgetful homotopy functor commutes with integer shifts. -/
@[stacks 05S6 "bounded-below finite filtered forgetful functor"]
noncomputable instance commShift : (Plus.Forget.homotopy C).CommShift ℤ :=
  inferInstanceAs
    (((FilteredObject.Finite.forget C ℤᵒᵖ).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh).CommShift ℤ)

end Plus.Forget.Homotopy

end CategoryTheory.FilteredObject.FiniteDerived
