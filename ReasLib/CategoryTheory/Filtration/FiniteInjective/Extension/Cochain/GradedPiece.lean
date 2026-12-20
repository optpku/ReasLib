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

public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Extension.Cochain.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Composition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated Graded Comparison for Cochain Extensions

This leaf transports an extension's associated-graded comparison to bounded-below cochain
complexes. It exposes component and naturality equations without requiring applications to unfold
the two composition comparisons.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.FilteredObject.Finite.FilteredInjective.Extension.Cochain

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]

/-- The associated-graded comparison of a filtered extension, transported to bounded-below
cochain complexes. -/
@[stacks 05U1 "bounded-below cochain associated-graded comparison"]
noncomputable def gradedIso {T : A ⥤+ B} (E : Extension T) (p : ℤ) :
    E.cochain ⋙
        (FilteredObject.Finite.AssociatedGraded.functor B ⋙
          GradedObject.eval p).mapCochainComplexPlus ≅
      (FilteredInjective.GradedPiece.functor (A := A) p).mapCochainComplexPlus ⋙
        T.obj.mapCochainComplexPlus :=
  Functor.Cochain.Plus.compIso (E.gradedIso p) ≪≫
    (Functor.Cochain.Plus.compIso
      (Iso.refl (FilteredInjective.GradedPiece.functor (A := A) p ⋙ T.obj))).symm

end CategoryTheory.FilteredObject.Finite.FilteredInjective.Extension.Cochain
