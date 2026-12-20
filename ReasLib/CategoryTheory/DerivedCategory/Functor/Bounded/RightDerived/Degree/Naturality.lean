/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of degrees of bounded-below right-derived models

A transformation between arbitrary bounded-below right-derived models induces a transformation
between every degree functor.  Keeping this construction below the canonical-model layer lets
comparison and uniqueness arguments reuse it without first choosing the project's standard model.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.degree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

/-- Evaluation in degree `i` is functorial in the chosen bounded-below
right-derived model. -/
@[stacks 015A "functor of bounded-below right-derived models in one degree"]
noncomputable def modelFunctor (i : ℤ) :
    (DerivedCategory.Plus A ⥤ DerivedCategory.Plus B) ⥤ A ⥤ B :=
  ((Functor.whiskeringLeft A (DerivedCategory.Plus A)
      (DerivedCategory.Plus B)).obj
      (DerivedCategory.Plus.singleFunctor A 0)) ⋙
    ((Functor.whiskeringRight A (DerivedCategory.Plus B) B).obj
      (DerivedCategory.Plus.homologyFunctor B i))

/-- A transformation of bounded-below right-derived models acts on every degree functor. -/
@[stacks 015A "naturality of bounded-below right-derived degrees"]
noncomputable def map
    {RF RG : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (τ : RF ⟶ RG) (i : ℤ) :
    RightDerived.degree RF i ⟶ RightDerived.degree RG i :=
  (modelFunctor i).map τ

/-- An isomorphism of bounded-below right-derived models acts on every degree functor. -/
@[stacks 015A "isomorphisms of bounded-below right-derived degrees"]
noncomputable def mapIso
    {RF RG : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B}
    (e : RF ≅ RG) (i : ℤ) :
    RightDerived.degree RF i ≅ RightDerived.degree RG i :=
  (modelFunctor i).mapIso e

end CategoryTheory.Functor.RightDerived.degree
