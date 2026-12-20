/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Functor
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization.Computation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Pasting

/-!
# Homology of termwise maps on bounded-below complexes

For an additive functor, ordinary homology after mapping a bounded-below complex agrees naturally
with homology after passing through the bounded-below homotopy and derived categories.  This does
not require a derived functor of the additive functor.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Plus.Homology

variable {A : Type u₁} {B : Type u₂}
variable [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
variable (F : A ⥤ B) [F.Additive] [HasDerivedCategory.{w} B]

/-- Ordinary homology of a termwise mapped bounded-below complex agrees with homology after
passing through the bounded-below derived category. -/
@[stacks 015H "homology after mapping a bounded-below complex"]
noncomputable def homologyIso (L : CochainComplex.Plus A) (n : ℤ) :
    ((CochainComplex.Plus.ι B).obj (F.mapCochainComplexPlus.obj L)).homology n ≅
      (DerivedCategory.Plus.homologyFunctor B n).obj
        (F.toBoundedBelowDerived.obj ((HomotopyCategory.Plus.quotient A).obj L)) :=
  (DerivedCategory.homologyFunctorFactors B n).symm.app
      ((CochainComplex.Plus.ι B).obj (F.mapCochainComplexPlus.obj L)) ≪≫
    (DerivedCategory.homologyFunctor B n).mapIso
      ((DerivedCategory.Plus.Qh.compInclusionIso B).symm.app
        (F.mapCochainComplexPlus.obj L)) ≪≫
    (DerivedCategory.Plus.homologyFunctor B n).mapIso
      ((DerivedCategory.Plus.quotientCompQhIso B).symm.app
        (F.mapCochainComplexPlus.obj L) ≪≫
        DerivedCategory.Plus.Qh.mapIso
          ((Functor.Homotopy.Plus.quotientIso F).app L))

namespace homologyIso

end homologyIso

/-- The homology comparisons assemble into a natural isomorphism on bounded-below complexes. -/
@[stacks 015H "natural homology comparison for bounded-below termwise maps"]
noncomputable def homologyFunctorIso (n : ℤ) :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι B ⋙
        HomologicalComplex.homologyFunctor B (up ℤ) n ≅
      HomotopyCategory.Plus.quotient A ⋙ F.toBoundedBelowDerived ⋙
        DerivedCategory.Plus.homologyFunctor B n :=
  Functor.HomologyComparison.pasteIso
    ⟨Functor.Homotopy.Plus.quotientIso F⟩
    ⟨HomotopyCategory.Plus.quotientCompιIso B⟩
    ⟨DerivedCategory.Plus.QhCompιIsoιCompQh B⟩
    (DerivedCategory.quotientCompQhIso B)
    (DerivedCategory.homologyFunctorFactors B n)

namespace homologyFunctorIso

end homologyFunctorIso

end CategoryTheory.Functor.Homotopy.Plus.Homology
