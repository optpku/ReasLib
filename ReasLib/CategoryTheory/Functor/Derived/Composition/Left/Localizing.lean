/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.Composition.Left
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Localizing
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Left-Derived Composition on a Localizing Generator

This leaf upgrades the componentwise comparison theorem for chosen left-derived models to a
natural isomorphism when one localized source object generates the whole source category. The
isomorphism-locus closure assumptions remain explicit: in applications they are supplied by
exactness and preservation of coproducts.
-/

open CategoryTheory.Limits

universe vA vB vC vDA vDB vE uA uB uC uDA uDB uE

namespace CategoryTheory.Functor.LeftDerived.Composition

variable {A : Type uA} {B : Type uB} {C : Type uC}
  {DA : Type uDA} {DB : Type uDB}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Category.{vDA} DA] [Category.{vDB} DB]
  [HasZeroObject DA] [Preadditive DA] [HasShift DA ℤ]
  [∀ n : ℤ, (shiftFunctor DA n).Additive] [Pretriangulated DA]
  {F : A ⥤ B} {G : B ⥤ C} {L : A ⥤ DA} {L' : B ⥤ DB}
  {LF : DA ⥤ DB} {LG : DB ⥤ C} {LGF : DA ⥤ C}

namespace Localizing

section GeneratedImage

variable [HasZeroObject B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]

end GeneratedImage

section GeneratedImages

variable {E : Type uE} [Category.{vE} E]
  [HasZeroObject B] [Preadditive B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
  {G₂ : B ⥤ E ⥤ C} {LG₂ : DB ⥤ E ⥤ C} {LGF₂ : DA ⥤ E ⥤ C}

end GeneratedImages

end Localizing

end CategoryTheory.Functor.LeftDerived.Composition
