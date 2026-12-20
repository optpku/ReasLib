/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation of cosimplicial objects

Mathlib defines `CosimplicialObject` opaquely, so instances attached to ordinary functor-category
evaluation do not automatically elaborate on its public surface. This leaf owns the canonical
evaluation functor and its basic API without exposing that implementation detail downstream.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.CosimplicialObject

/-- Cosimplicial objects inherit zero morphisms pointwise from their target category. -/
@[stacks 018Z "zero morphisms of cosimplicial objects"]
instance hasZeroMorphisms (A : Type u) [Category.{v} A] [HasZeroMorphisms A] :
    HasZeroMorphisms (CosimplicialObject A) :=
  inferInstanceAs (HasZeroMorphisms (SimplexCategory ⥤ A))

/-- Cosimplicial objects inherit their preadditive structure pointwise from the target category. -/
@[stacks 018Z "preadditive structure on cosimplicial objects"]
instance preadditive (A : Type u) [Category.{v} A] [Preadditive A] :
    Preadditive (CosimplicialObject A) :=
  inferInstanceAs (Preadditive (SimplexCategory ⥤ A))

/-- Evaluation of a cosimplicial object at a simplex. -/
@[stacks 018Z "evaluation of cosimplicial objects"]
def evaluation (A : Type u) [Category.{v} A] (Delta : SimplexCategory) :
    CosimplicialObject A ⥤ A :=
  (CategoryTheory.evaluation SimplexCategory A).obj Delta

namespace evaluation

end evaluation

end CategoryTheory.CosimplicialObject
