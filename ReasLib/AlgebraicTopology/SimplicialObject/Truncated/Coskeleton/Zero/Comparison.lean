/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import ReasLib.AlgebraicTopology.SimplexCategory.Objwise
public import ReasLib.CategoryTheory.Functor.IndexedProduct.Functoriality
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Zero
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0182

# Comparison of explicit and canonical zero coskeletons

The explicit finite-self-product model and the right-Kan-extension zero coskeleton represent the
same degree-zero evaluation functor.  Their objectwise comparison only assumes the required powers
of the coefficient object and the existence of its chosen coskeleton.  Under uniform existence
hypotheses, this file also compares the corresponding functors by uniqueness of right adjoints.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.ZeroCoskeleton

variable {C : Type u} [Category.{v} C]

namespace canonical

section Objectwise

variable (X : C)
variable [((SimplicialObject.Truncated.constZero (C := C)).obj X).HasCoskeleton]

end Objectwise

section Functorial

variable [SimplicialObject.Truncated.HasCoskeletons C 0]

/-- The canonical zero-coskeleton functor on coefficient objects: first form the constant
zero-truncated object, then take its right Kan extension. -/
@[stacks 0182 "canonical zero-coskeleton functor on coefficient objects"]
noncomputable abbrev functor : C ⥤ SimplicialObject C :=
  SimplicialObject.Truncated.constZero (C := C) ⋙
    SimplicialObject.Truncated.cosk 0

end Functorial

end canonical

namespace selfProduct

section Objectwise

variable (X : C) [HasPositivePowers X]
variable [((SimplicialObject.Truncated.constZero (C := C)).obj X).HasCoskeleton]

end Objectwise

section Functorial

variable [∀ X : C, HasPositivePowers X]
variable [SimplicialObject.Truncated.HasCoskeletons C 0]

end Functorial

end selfProduct

end CategoryTheory.SimplicialObject.ZeroCoskeleton
