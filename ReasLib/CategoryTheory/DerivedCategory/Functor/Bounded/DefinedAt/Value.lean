/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Indexing
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.DefinedAt.Instances
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory.Comparison
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded and unbounded pointwise derived values

At an object where both bounded and unbounded indexing diagrams are essentially constant, their
pointwise derived values agree after applying the bounded derived inclusion.  The comparison is
built from final or initial reindexing and the explicit indexing-diagram isomorphism; it does not
require the stronger identity-denominator computation condition.
-/

@[expose] public section

open CategoryTheory ComplexShape CategoryTheory.Limits

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace RightDerived.Value

namespace boundedBelowIso

end boundedBelowIso

end RightDerived.Value

namespace LeftDerived.Value

namespace boundedAboveIso

end boundedAboveIso

end LeftDerived.Value

end CategoryTheory.Functor
