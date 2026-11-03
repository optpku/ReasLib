/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Generated.Comparison
public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Counit.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018U

# Abelian skeleton-generated comparisons

In an abelian category, the image of the skeleton counit is bounded-degree generation. Once the
counit is monomorphic, the generic comparison constructors give canonical objectwise and natural
isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Skeleton

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace generated.subobjectIso

end generated.subobjectIso

namespace generated.isoApp

end generated.isoApp

namespace generated.iso

end generated.iso

end CategoryTheory.SimplicialObject.Skeleton
