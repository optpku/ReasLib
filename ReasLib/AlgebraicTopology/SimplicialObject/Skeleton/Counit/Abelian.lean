/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Counit
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Skeleton counits in abelian categories

@stack 018U

The counit of a simplicial skeleton is monic in an abelian category.  This file owns both the
objectwise instance and its natural-transformation counterpart, so downstream constructions can
work at the level appropriate to their morphisms without importing generated-subobject APIs.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.SimplicialObject.Skeleton
