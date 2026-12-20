/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import ReasLib.AlgebraicTopology.CosimplicialObject.Evaluation
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018Z

# Abelian cosimplicial objects

`CosimplicialObject` is an opaque definition in mathlib, so functor-category instances do not
automatically unfold through it. This file registers the canonical abelian structure explicitly.
-/

@[expose] public section

universe v u

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- 018Z (Lemma 14.22.1 (1)): cosimplicial objects valued in an abelian category form an
abelian category. -/
@[stacks 018Z]
noncomputable instance abelian : Abelian (CosimplicialObject A) :=
  Abelian.functorCategoryAbelian

end CategoryTheory.CosimplicialObject
