/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import Mathlib.CategoryTheory.Shift.SingleFunctorsLift
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localization Models for Bounded Derived Single Objects

The canonical single-object functors into bounded derived categories are
defined by lifting the ambient derived single functors.  This module records
the subordinate models obtained by first entering the bounded homotopy
category and then localizing, together with their canonical comparisons.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

namespace DerivedCategory.singleFunctor

/-- A single object in the homotopy category becomes the corresponding
single object after derived localization. -/
@[stacks 015A]
noncomputable def compQhIso (C : Type u) [Category.{v} C]
    [Abelian C] [HasDerivedCategory.{w} C] (n : ℤ) :
    HomotopyCategory.singleFunctor C n ⋙ DerivedCategory.Qh ≅
      DerivedCategory.singleFunctor C n :=
  ((SingleFunctors.evaluation C (DerivedCategory C) n).mapIso
    (DerivedCategory.singleFunctorsPostcompQhIso C)).symm

end DerivedCategory.singleFunctor

namespace DerivedCategory.Plus.singleFunctor

/-- The localization model of the degree-`n` single-object functor into
`D⁺(C)`. -/
@[stacks 015A]
noncomputable def fromHomotopy (C : Type u) [Category.{v} C]
    [Abelian C] [HasDerivedCategory.{w} C] (n : ℤ) :
    C ⥤ DerivedCategory.Plus C :=
  HomotopyCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Qh

namespace fromHomotopy

/-- After bounded-below inclusion, the localization model is the ambient
derived single-object functor. -/
@[stacks 015A]
noncomputable def compInclusionIso (C : Type u) [Category.{v} C]
    [Abelian C] [HasDerivedCategory.{w} C] (n : ℤ) :
    fromHomotopy C n ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.singleFunctor C n :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
      (DerivedCategory.Plus.QhCompιIsoιCompQh C) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (HomotopyCategory.Plus.singleFunctorCompιIso C n)
        DerivedCategory.Qh ≪≫
      DerivedCategory.singleFunctor.compQhIso C n

/-- The bounded-below localization model is canonically isomorphic to the
canonical bounded-below single-object functor. -/
@[stacks 015A]
noncomputable def iso (C : Type u) [Category.{v} C]
    [Abelian C] [HasDerivedCategory.{w} C] (n : ℤ) :
    fromHomotopy C n ≅ DerivedCategory.Plus.singleFunctor C n :=
  ((Functor.FullyFaithful.ofFullyFaithful
      (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C)).whiskeringRight C).preimageIso
    (compInclusionIso C n ≪≫
      (DerivedCategory.Plus.singleFunctorιIso C n).symm)

end fromHomotopy

end DerivedCategory.Plus.singleFunctor

namespace DerivedCategory.Minus.singleFunctor

namespace fromHomotopy

end fromHomotopy

end DerivedCategory.Minus.singleFunctor

namespace DerivedCategory.Bounded.singleFunctor

namespace fromHomotopy

end fromHomotopy

end DerivedCategory.Bounded.singleFunctor

end CategoryTheory
