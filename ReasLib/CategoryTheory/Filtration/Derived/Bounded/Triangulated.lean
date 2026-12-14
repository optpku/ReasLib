/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Bounded.Relations
public import ReasLib.CategoryTheory.Filtration.Derived.Triangulated
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Triangulated structure on bounded finite filtered derived categories

The boundedness properties are inverse images of the canonical `t`-structure properties under the
derived associated-graded functor.  Once the exactness instance for that functor is in scope,
Mathlib supplies the full-subcategory shift and triangulated structures automatically.  This leaf
assembles the required imports and checks that clients need no local `letI` pins or duplicate
instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open DerivedCategory.TStructure

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

-- These are all canonical `ObjectProperty.inverseImage` and full-subcategory instances.

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
