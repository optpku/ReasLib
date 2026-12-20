/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.Naturality
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Naturality of Bounded-Below Right-Derived Model Comparisons

The localization-model and canonical-single degree constructions are functors
of the chosen right-derived model. Their pointwise comparison is promoted to
a natural isomorphism between those model functors.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.degree.fromHomotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

/-- Evaluation through the localization-model single functor is functorial in
the chosen bounded-below right-derived model. -/
@[stacks 015A "localization-model right-derived degree functor"]
noncomputable def modelFunctor (i : ℤ) :
    (DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) ⥤ A ⥤ B :=
  ((Functor.whiskeringLeft A (DerivedCategory.Plus A)
      (DerivedCategory.Plus B)).obj
      (DerivedCategory.Plus.singleFunctor.fromHomotopy A 0)) ⋙
    ((Functor.whiskeringRight A (DerivedCategory.Plus B) B).obj
      (DerivedCategory.Plus.homologyFunctor B i))

/-- A transformation of right-derived models acts on localization-model
degree functors. -/
@[stacks 015A "naturality of localization-model right-derived degrees"]
noncomputable def map
    {RF RG : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (τ : RF ⟶ RG) (i : ℤ) :
    (modelFunctor i).obj RF ⟶ (modelFunctor i).obj RG :=
  (modelFunctor i).map τ

/-- An isomorphism of right-derived models acts on localization-model degree
functors. -/
@[stacks 015A "localization-model right-derived degree isomorphism"]
noncomputable def mapIso
    {RF RG : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (e : RF ≅ RG) (i : ℤ) :
    (modelFunctor i).obj RF ≅ (modelFunctor i).obj RG :=
  (modelFunctor i).mapIso e

namespace iso

end iso

end CategoryTheory.Functor.RightDerived.degree.fromHomotopy
