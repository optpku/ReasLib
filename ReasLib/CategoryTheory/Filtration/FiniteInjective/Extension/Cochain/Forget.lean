/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Extension.Cochain.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Functor.Composition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetful Comparison for Cochain Extensions

This leaf transports an extension's forgetful comparison to bounded-below cochain complexes and
provides the component and naturality equations used by applications.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective.Extension.Cochain

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]

/-- The forgetful comparison of a filtered extension, transported to bounded-below cochain
complexes. -/
@[stacks 05U1 "bounded-below cochain forgetful comparison"]
noncomputable def forgetIso {T : A ⥤+ B} (E : Extension T) :
    E.cochain ⋙
        (DecreasingFilteredObject.Finite.Forget.functor B).mapCochainComplexPlus ≅
      (forget A).mapCochainComplexPlus ⋙ T.obj.mapCochainComplexPlus :=
  Functor.Cochain.Plus.compIso E.forgetIso ≪≫
    (Functor.Cochain.Plus.compIso (Iso.refl (forget A ⋙ T.obj))).symm

end CategoryTheory.DecreasingFilteredObject.Finite.FilteredInjective.Extension.Cochain
