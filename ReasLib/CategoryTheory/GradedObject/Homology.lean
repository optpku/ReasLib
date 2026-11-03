/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.CategoryTheory.GradedObject.Preadditive

/-!
# Homology in categories of graded objects

This file isolates the compatibility bridge between the pointwise zero-morphism instance on
graded objects and the canonical homology package of an abelian category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.GradedObject

variable {β : Type w} {C : Type u} [Category.{v} C]

end CategoryTheory.GradedObject
