/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below

/-!
# Naturality of bounded-below homology comparisons

The comparison between ordinary homology of a termwise mapped bounded-below complex and
homology in the bounded-below derived category is natural in the additive functor. Named
source and target transformations hide the required whiskering from downstream users.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.Homotopy.Plus.Homology

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]
  {F G : A ⥤ B} [F.Additive] [G.Additive]

/-- A natural transformation of additive functors acts on ordinary homology after termwise
mapping of bounded-below complexes. -/
@[stacks 015H "naturality source for bounded-below homology comparison"]
noncomputable abbrev cochainNatTrans (α : F ⟶ G) (n : ℤ) :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι B ⋙
        HomologicalComplex.homologyFunctor B (up ℤ) n ⟶
      G.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι B ⋙
        HomologicalComplex.homologyFunctor B (up ℤ) n :=
  Functor.whiskerRight (Functor.Cochain.Plus.natTrans α)
    (CochainComplex.Plus.ι B ⋙
      HomologicalComplex.homologyFunctor B (up ℤ) n)

/-- A natural transformation of additive functors acts after passage through the
bounded-below homotopy and derived categories and then taking homology. -/
@[stacks 015H "naturality target for bounded-below homology comparison"]
noncomputable abbrev derivedNatTrans (α : F ⟶ G) (n : ℤ) :
    HomotopyCategory.Plus.quotient A ⋙ F.toBoundedBelowDerived ⋙
        DerivedCategory.Plus.homologyFunctor B n ⟶
      HomotopyCategory.Plus.quotient A ⋙ G.toBoundedBelowDerived ⋙
        DerivedCategory.Plus.homologyFunctor B n :=
  Functor.whiskerLeft (HomotopyCategory.Plus.quotient A)
    (Functor.whiskerRight (NatTrans.toBoundedBelowDerived α)
      (DerivedCategory.Plus.homologyFunctor B n))

namespace homologyFunctorIso

end homologyFunctorIso

end CategoryTheory.Functor.Homotopy.Plus.Homology
