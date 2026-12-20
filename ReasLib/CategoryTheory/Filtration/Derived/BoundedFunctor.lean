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

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedQuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below functors on finite filtered derived categories

This module separates the concrete homotopy-level functors, their Prop-valued inversion
certificates, and the corresponding localization lifts.  In particular, descended functors take
their certificate explicitly, so their data does not silently depend on a provisional proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MorphismProperty

noncomputable section

universe v u

namespace CategoryTheory.FilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory C] [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.GradedPiece

/-- The bounded-below homotopy-to-derived functor given by the `p`-th associated-graded piece. -/
@[stacks 05S6 "bounded-below finite filtered graded-piece functor"]
noncomputable def homotopy (p : ℤ) :
    HomotopyCategory.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ DerivedCategory.Plus C :=
  (FilteredObject.Finite.AssociatedGraded.functor C ⋙ GradedObject.eval p).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh

end Plus.GradedPiece

namespace Plus.Forget

/-- The bounded-below homotopy-to-derived functor obtained by forgetting the filtration. -/
@[stacks 05S6 "bounded-below finite filtered forgetful functor"]
noncomputable def homotopy :
    HomotopyCategory.Plus (FilteredObject.Finite C ℤᵒᵖ) ⥤ DerivedCategory.Plus C :=
  (FilteredObject.Finite.forget C ℤᵒᵖ).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh

end Plus.Forget

end CategoryTheory.FilteredObject.FiniteDerived
